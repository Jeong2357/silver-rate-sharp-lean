-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Complex.ExponentialBounds
import Manuscript.Section6.TagProof

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {y : ℝ} {i j l : ℕ} {T : Finset ℕ}
def tailFactor (D : Data) (j l : ℕ) := ∏ v ∈ Ioc j l, (1-D.b v/D.κ)
lemma nonHit {B M : ℝ} (hd : D.std B M) (hi : i ∈ Icc 1 D.n) : 1-D.b i/D.κ ≠ 0 := by
  have hk : 0 < D.κ := by linarith [hd.1]
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  have he : D.b i = D.h ⟨i-1,by omega⟩ := by
    unfold Data.b
    rw [if_neg (by omega), List.getElem?_eq_getElem (by simp;omega)]
    simp
  rw [he,sub_ne_zero,ne_comm,ne_eq,div_eq_one_iff_eq hk.ne']
  exact hd.2.2.2.2.2.2.1 _

lemma tailG (D : Data) (j u : ℕ) : (tailBlock D j).g u = 0 := rfl

lemma tailOk {B M : ℝ} (hd : D.std B M) (hj : j < i) (hi : i ≤ D.n) :
    (tailBlock D j).ok D j i := by
  have tailQ (u : ℕ) : (tailBlock D j).q u = 0 := rfl
  let u : Space 0 := WithLp.toLp 2 ![(1:ℝ)]
  have hu : u ≠ 0 := by
    intro h; have he := congrArg (fun x : Space 0 => x 0) h
    change (1:ℝ) = 0 at he
    norm_num at he
  have hn (l : ℕ) (hl : l ≤ i) : tailFactor D j l ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro v hv
    have := mem_Ioc.mp hv
    exact nonHit hd (mem_Icc.mpr ⟨by omega,by omega⟩)
  refine ⟨hj,hi,smul_ne_zero (hn j hj.le) hu,smul_ne_zero (hn i le_rfl) hu,?_⟩
  intro l hl
  have he : tailFactor D j (l+1) = (1-D.b (l+1)/D.κ)*tailFactor D j l := by
    unfold tailFactor
    rw [prod_Ioc_succ_top (mem_Ico.mp hl).1,mul_comm]
  have ht : (tailBlock D j).x (l+1) =
      (1-D.b (l+1)/D.κ) • (tailBlock D j).z l := by
    change tailFactor D j (l+1) • u = (1-D.b (l+1)/D.κ) • (tailFactor D j l • u)
    rw [he,mul_smul]
  refine ⟨?_,le_rfl,?_,?_,?_⟩
  · rw [tailG,add_zero]; rfl
  · simp [Block.dual,tailG,tailQ]
  · rw [tailG,smul_zero,zero_add]; exact ht
  · simp [Block.dual,tailG,tailQ]

lemma tailPair (D : Data) (j l : ℕ) :
    ⟪(tailBlock D j).z l,(tailBlock D j).x j⟫_ℝ =
      tailFactor D j l * ‖(tailBlock D j).x j‖^2 := by
  have hz : (tailBlock D j).z l = tailFactor D j l • (tailBlock D j).x j := by
    simp [tailFactor,tailBlock]; rfl
  rw [hz,real_inner_smul_left,real_inner_self_eq_norm_sq]

lemma tailProdBound (hp : 0 < Y D y) (hk : Y D y < D.κ) (hl : l ≤ i) :
    |tailFactor D j l| ≤ exp (∑ v ∈ Ioc j i, log (1+|D.b v|/Y D y)) := by
  have hk' := hp.trans hk
  apply le_trans _ (exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg
    (show Ioc j l ⊆ Ioc j i from Ioc_subset_Ioc_right hl)
    (fun v _ _ => log_nonneg (show 1 ≤ 1 + |D.b v|/Y D y from
      le_add_of_nonneg_right (by positivity)))))
  rw [tailFactor,abs_prod,exp_sum]
  apply prod_le_prod (fun _ _ => abs_nonneg _)
  intro v _
  rw [exp_log (by positivity)]
  apply (abs_sub _ _).trans
  rw [abs_one,abs_div,abs_of_pos hk']
  exact add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg _) hp hk.le) _

lemma tailShort (hp : 0 < Y D y) (hk : Y D y < D.κ) (hl : l ≤ i)
    (hs : ¬long D y (Ioc j i)) : tailFactor D j l ∈ Set.Icc (0:ℝ) (exp 1) := by
  refine ⟨?_,?_⟩
  · apply prod_nonneg
    intro v hv
    have h := (le_abs_self _).trans (shortBound hs (Ioc_subset_Ioc_right hl hv))
    exact sub_nonneg.mpr ((div_le_one (hp.trans hk)).mpr (h.trans hk.le))
  apply (le_abs_self _).trans
  apply (tailProdBound hp hk hl).trans
  rw [exp_le_exp]
  calc
    _ ≤ ∑ v ∈ Ioc j i, |D.b v| / Y D y := by
      apply sum_le_sum
      intro v _
      linarith [log_le_sub_one_of_pos (show 0 < 1+|D.b v|/Y D y by positivity)]
    _ ≤ 1 := by rw [← sum_div,div_le_one hp];exact le_of_not_gt hs

lemma tailSmall (hp : 0 < Y D y) (hk : Y D y < D.κ) (hl : 2 ≤ Λ D y)
    (hs : ¬long D y (Ioc j i)) : (tailBlock D j).small D y j i := by
  intro v hv
  have h := tailShort hp hk (mem_Ico.mp hv).2.le hs
  have he : exp 1 ≤ Λ D y ^ 6 := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 6
    linarith [Real.exp_one_lt_d9]
  rw [tailPair]
  exact ⟨⟨mul_nonneg h.1 (sq_nonneg _),mul_le_mul_of_nonneg_right (h.2.trans he) (sq_nonneg _)⟩,
    by rw [tailG,inner_zero_left];exact ⟨le_rfl,by positivity⟩⟩

lemma tailAbs (hp : 0 < Y D y) (hk : Y D y < D.κ)
    (he : tailSet D y T i = Ioc j i) :
    (tailBlock D j).absolute D y (exp (chargeIndex D y T i+2)) j i := by
  intro v hv
  have hv' := (mem_Ico.mp hv).2.le
  have ht : |tailFactor D j v| ≤ exp (chargeIndex D y T i+2) := by
    unfold chargeIndex
    rw [he]
    dsimp only
    split
    next h =>
      exact (tailProdBound hp hk hv').trans (exp_le_exp.mpr
        ((muLe hp _).trans ((Nat.le_ceil _).trans (by linarith))))
    next h =>
      have hb := tailShort hp hk hv' h
      rw [abs_of_nonneg hb.1]
      exact hb.2.trans (exp_le_exp.mpr (by norm_num))
  rw [tailPair,abs_mul,abs_of_nonneg (sq_nonneg ‖(tailBlock D j).x j‖)]
  exact ⟨mul_le_mul_of_nonneg_right ht (sq_nonneg _),by rw [tailG,inner_zero_left,abs_zero]; positivity⟩

end
end Manuscript
