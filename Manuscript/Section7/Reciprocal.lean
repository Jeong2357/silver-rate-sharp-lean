-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.BackwardUpper

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Back
open MeasureTheory
variable {κ η z x : ℝ} {D : Data} {k v u w : ℕ} {ξ : ℕ → ℝ}
def primitive (κ η x : ℝ) := ∫ t in 1+η..x, 1/slope κ η t

lemma invInt (hk : 1 ≤ κ) (η : ℝ) (hz : 0 < z) (hx : 0 < x) :
    IntervalIntegrable (fun t => 1 / slope κ η t) volume z x :=
  (continuousOn_const.div (slopeCont κ η).continuousOn
    fun t ht => (slopePos hk η ((lt_min hz hx).trans_le ht.1)).ne').intervalIntegrable

lemma primitiveDiff (hk : 1 ≤ κ) (he : 0 ≤ η) (hz : 0 < z) (hx : 0 < x) :
    primitive κ η x - primitive κ η z = ∫ t in z..x, 1/slope κ η t := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (invInt hk η (by linarith : 0 < 1+η) hz) (invInt hk η hz hx)
  unfold primitive
  linarith

lemma primitiveUpper (hk : 1 ≤ κ) (he : 0 ≤ η) (hx : 0 < x) :
    primitive κ η x ≤ x := by
  have hp : 0 < 1+η := by linarith
  unfold primitive
  rcases le_total x (1+η) with h|h
  · rw [intervalIntegral.integral_symm]
    have ht := intervalIntegral.integral_nonneg (μ:=volume) (f:=fun t => 1/slope κ η t) h
      (fun t ht => (one_div_pos.mpr (slopePos hk η (hx.trans_le ht.1))).le)
    exact (neg_nonpos.mpr ht).trans hx.le
  have h₁ := intervalIntegral.integral_mono_on (g:=fun _ => (1:ℝ)) h
    (invInt hk η hp hx) intervalIntegrable_const (by
      intro t ht
      apply (div_le_one (slopePos hk η (hp.trans_le ht.1))).mpr
      rw [saturatedAt ht.1]
      linarith [div_le_div_of_nonneg_right (show 1 ≤ t by linarith [ht.1]) (by linarith : 0 ≤ κ)])
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one] at h₁
  linarith

lemma primitiveLower (hk : 1 ≤ κ) (he : 0 ≤ η) (hz : 1+η ≤ z) (hx : z ≤ x) :
    z-1-η-z^2/κ ≤ primitive κ η x := by
  have hp : 0 < 1+η := by linarith
  have hz' := hp.trans_le hz
  have hk' := zero_lt_one.trans_le hk
  have h₁ : primitive κ η z ≤ primitive κ η x := by
    rw [← sub_nonneg,primitiveDiff hk he hz' (hz'.trans_le hx)]
    exact intervalIntegral.integral_nonneg hx fun t ht =>
      (one_div_pos.mpr (slopePos hk η (hz'.trans_le ht.1))).le
  have hl : 0 < 1+z/κ := by positivity
  have ht := intervalIntegral.integral_mono_on (f:=fun _ => 1/(1+z/κ)) hz
    intervalIntegrable_const (invInt hk η hp hz') (by
      intro t ht
      apply one_div_le_one_div_of_le (slopePos hk η (hp.trans_le ht.1))
      rw [saturatedAt ht.1]
      linarith [div_le_div_of_nonneg_right ht.2 hk'.le,one_div_pos.mpr hk'])
  rw [intervalIntegral.integral_const,smul_eq_mul,← mul_div_assoc,mul_one] at ht
  apply le_trans _ (ht.trans h₁)
  rw [le_div_iff₀ hl]
  field_simp
  nlinarith [mul_pos hz' (sq_pos_of_pos hz'),mul_nonneg he hk'.le,
    mul_nonneg (mul_nonneg he hk'.le) hz'.le]

lemma partialLower (hr : run D k v η ξ) (hk : 1 ≤ D.κ) (he : 0 ≤ η)
    (hu : k ≤ u) (hw : w ∈ Ioo u v) (hh : 1+η ≤ D.b w) (hh' : D.b w < D.κ) :
    (∑ i ∈ Ioo u w, D.b i) ≤ ξ u-D.b w+1+η+(D.b w)^2/D.κ := by
  obtain ⟨h₀,h₁⟩ := mem_Ioo.mp hw
  have h₂ := rootLarge hr hk he (mem_Ioo.mpr ⟨hu.trans_lt h₀,h₁⟩) hh hh'
  have ht : (∑ i ∈ Ioo u w, D.b i) ≤
      primitive D.κ η (ξ u) - primitive D.κ η (ξ (w-1)) := by
    rw [← telescope (fun i => primitive D.κ η (ξ i)) (show u ≤ w-1 by omega),
      show Ioc u (w-1)=Ioo u w by ext; simp only [mem_Ioc,mem_Ioo]; omega]
    apply sum_le_sum
    intro i hi
    obtain ⟨h₃,h₄⟩ := mem_Ioo.mp hi
    have hx := hr.2.1 (i-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
    have hz := hr.2.1 i (mem_Ico.mpr ⟨by omega,by omega⟩)
    rw [primitiveDiff hk he hz hx]
    exact signedStep D.κ η (D.b i) _ _ hk he hx hz
      (hr.2.2 i (mem_Ioo.mpr ⟨by omega,by omega⟩)).1
  have hp := primitiveUpper hk he (hr.2.1 u (mem_Ico.mpr ⟨hu,h₀.trans h₁⟩))
  linarith [primitiveLower hk he hh h₂]

end Back

end
end Manuscript
