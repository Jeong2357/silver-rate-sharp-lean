-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Draw

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {v : Trial 1 (1/D.κ)} {q : Block} {k : ℕ}
def length (D : Data) (v : Trial 1 (1/D.κ)) (j : ℕ) :=
  ‖iterate D.h v.g v.x j‖

lemma gainDraw (hq : q.ok D k j) (h : drawn D v q k j) :
    0 < length D v j ∧ q.gain k j = log (length D v j)-log (length D v k) := by
  obtain ⟨t,ht,T,hT⟩ := h
  have hx := norm_pos_iff.mpr hq.2.2.1
  have hy := norm_pos_iff.mpr hq.2.2.2.1
  rw [length,length,hT j (mem_Icc.mpr ⟨hq.1.le,le_rfl⟩),hT k (mem_Icc.mpr ⟨le_rfl,hq.1.le⟩),
    norm_smul,norm_smul,T.norm_map,T.norm_map,Real.norm_eq_abs,abs_of_pos ht,
    ← log_div (by positivity) (by positivity),mul_div_mul_left _ _ ht.ne']
  exact ⟨mul_pos ht hy,rfl⟩

lemma tailGain {B M : ℝ} (hd : D.std B M) (hk : k < j) (hj : j ≤ D.n) :
    (tailBlock D k).gain k j = ∑ i ∈ Ioc k j, log |1-D.b i/D.κ| := by
  let u : Space 0 := WithLp.toLp 2 ![(1:ℝ)]
  have hu : u ≠ 0 := by
    intro h
    have he := congrArg (fun x : Space 0 => x 0) h
    change (1:ℝ) = 0 at he;norm_num at he
  have hx (i : ℕ) (hi : i ∈ Ioc k j) : 1-D.b i/D.κ ≠ 0 := by
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    exact nonHit hd (mem_Icc.mpr ⟨by omega,by omega⟩)
  change log (‖tailFactor D k j • u‖/‖tailFactor D k k • u‖) = _
  rw [norm_smul,norm_smul,tailFactor,tailFactor,Ioc_self,prod_empty,norm_one,one_mul,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu),Real.norm_eq_abs,log_abs,log_prod hx]
  simp only [log_abs]

lemma gainTotal {B M : ℝ} (hd : D.std B M) (hσ : σ ≤ D.n) (hR : ∀ j ∈ R, j ≤ σ)
    (hb : ∀ j ∈ R, (b j).ok D (prev R j) j)
    (hx : v.x ≠ 0) (hv : ∀ j ∈ R, drawn D v (b j) (prev R j) j)
    (ht : R.sup id < σ → drawn D v (tailBlock D (R.sup id)) (R.sup id) σ)
    (hi : i ≤ σ) (hi' : R.sup id ≤ i) :
    0 < length D v i ∧
    (∑ j ∈ R, (b j).gain (prev R j) j)+(∑ j ∈ Ioc (R.sup id) i, log |1-D.b j/D.κ|) =
      log (length D v i/‖v.x‖) := by
  have h₀ : length D v 0 = ‖v.x‖ := rfl
  have he : (∑ j ∈ R, (b j).gain (prev R j) j) =
      log (length D v (R.sup id))-log ‖v.x‖ := by
    rw [← h₀,← sumDiff R σ (fun j => log (length D v j))]
    exact sum_congr rfl (fun j hj => (gainDraw (hb _ hj) (hv _ hj)).2)
  rw [he]
  rcases hi'.lt_or_eq with h|h
  · obtain ⟨t,hp,T,hT⟩ := ht (h.trans_le hi)
    have hv' : drawn D v (tailBlock D (R.sup id)) (R.sup id) i :=
      ⟨t,hp,T,fun j hj => hT _ (Icc_subset_Icc_right hi hj)⟩
    obtain ⟨hp',he'⟩ := gainDraw (tailOk hd h (hi.trans hσ)) hv'
    rw [tailGain hd h (hi.trans hσ)] at he'
    rw [he',log_div hp'.ne' (norm_ne_zero_iff.mpr hx)]
    exact ⟨hp',by ring⟩
  subst i
  have hp : 0 < length D v (R.sup id) := by
    rcases R.eq_empty_or_nonempty with hr|hr
    · rw [hr,sup_empty,show (⊥:ℕ) = 0 from rfl,h₀]
      exact norm_pos_iff.mpr hx
    obtain ⟨j,hj,hr'⟩ := exists_mem_eq_sup R hr id
    rw [hr']; exact (gainDraw (hb _ hj) (hv _ hj)).1
  simp only [Ioc_self,sum_empty,add_zero,log_div hp.ne' (norm_ne_zero_iff.mpr hx),and_true]
  exact hp

end Chain

end
end Manuscript
