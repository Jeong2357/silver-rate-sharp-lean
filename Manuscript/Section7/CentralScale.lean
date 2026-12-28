-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.IntegralError
import Manuscript.Section7.Reciprocal

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Back
variable {D : Data} {B M y t : ℝ} {k j v u : ℕ}

lemma centralP (hy : (1000:ℝ)^50 ≤ y) (hl : Λ D y = y^8) :
    1 ≤ P D y ∧ 2*P D y ≤ X y*margin y ∧ X y*margin y ≤ δ y*X y := by
  have h₁ : 256 ≤ y := le_trans (by norm_num) hy
  have hp : 0 < y := by linarith
  have hr := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/2)
  rw [← sqrt_eq_rpow] at hr
  have hs : 16*sqrt y ≤ y := by
    have ht : 16 ≤ sqrt y := le_sqrt_of_sq_le (by linarith)
    nlinarith [sq_sqrt hp.le]
  have hx : 0 < X y := exp_pos _
  have h₈ : y^8 ≤ X y := by
    apply (log_le_iff_le_exp (by positivity : (0:ℝ) < y^8)).mp
    rw [log_pow]
    push_cast
    linarith
  have hm : 1/y ≤ margin y := by
    rw [one_div,← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have ht : margin y ≤ δ y := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h₂ : 2 ≤ y^7 := le_trans (by norm_num : (2:ℝ) ≤ 256^7)
    (pow_le_pow_left₀ (by norm_num) h₁ 7)
  rw [P,hl]
  refine ⟨(one_le_div (by positivity)).mpr h₈,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hm hx.le)
    field_simp
    <;> linarith
  exact (mul_le_mul_of_nonneg_left ht hx.le).trans_eq (mul_comm _ _)

lemma sizeY (hd : D.std B M) (ht : star t D.H) (hy : (1000:ℝ)^50 ≤ y) (hy' : y ≤ t) :
    0 < Y D y ∧ 2*Y D y ≤ D.κ ∧ Y D y ^ 2 / D.κ ≤ P D y ∧
    1 ≤ P D y ∧ 2*P D y ≤ X y*margin y ∧ X y*margin y ≤ δ y*X y := by
  have h₁ : 2 ≤ y := le_trans (by norm_num) hy
  have hp : 0 < D.κ := by linarith [hd.1]
  have hx : 0 < X y := exp_pos _
  have hk := hd.2.2.1
  have hH := hd.2.1
  obtain ⟨hs,hl⟩ := scaleCentral D t ht (by linarith) y ⟨by linarith,hy'⟩
  have h₂ : 1 ≤ y^8 := one_le_pow₀ (by linarith)
  have h₃ : 0 < Λ D y := hl.symm ▸ (zero_lt_one.trans_le h₂)
  refine ⟨mul_pos hx h₃,?_,?_,centralP hy hl⟩
  · rw [Y,hl]
    have h₄ : y^8 ≤ y^32 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith [mul_le_mul_of_nonneg_right h₄ hx.le]
  apply (scaleInequalities (D:=D) (by linarith : 1 ≤ y) hp).2.trans
  exact div_le_self (div_pos hx h₃).le (hl.symm ▸ h₂)

lemma absSum (h : ¬long D y (Ioc k j)) (hu : k ≤ u) (hv : v ≤ j) :
    ∑ i ∈ Ioo u v, |D.b i| ≤ Y D y := by
  apply le_trans _ (le_of_not_gt h)
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨ha,hb⟩ := mem_Ioo.mp hi
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  exact fun _ _ _ => abs_nonneg _

lemma splitMass (D : Data) {w : ℕ} (hw : w ∈ Ioo u v) (hp : 0 < D.b w) :
    sumPos D u v = sumPos D u w + D.b w + sumPos D w v := by
  obtain ⟨hu,hv⟩ := mem_Ioo.mp hw
  have he : Ioo u v = insert w (Ioo u w ∪ Ioo w v) := by
    ext i; simp only [mem_Ioo,mem_insert,mem_union];omega
  have hd : Disjoint (Ioo u w) (Ioo w v) := by simp only [disjoint_left,mem_Ioo];omega
  rw [sumPos,sumPos,sumPos,he,sum_insert (by simp),sum_union hd,max_eq_left hp.le]
  ring

lemma signedSum (D : Data) {w : ℕ} :
    sumPos D u w = (∑ i ∈ Ioo u w, D.b i) + sumNeg D u w := by
  unfold sumPos sumNeg
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  grind
end Back

end
end Manuscript
