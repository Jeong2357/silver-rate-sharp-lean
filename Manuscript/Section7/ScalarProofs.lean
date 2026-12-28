-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Definitions

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma slopeCont (κ η : ℝ) : Continuous (slope κ η) := by
  unfold slope
  fun_prop

lemma slopeMono {κ : ℝ} (hk : 1 ≤ κ) (η : ℝ) : Monotone (slope κ η) := by
  have hp : 0 < κ := by linarith
  have hq : 0 ≤ 1-1/κ := sub_nonneg.mpr ((div_le_one hp).mpr hk)
  intro x y h
  unfold slope
  gcongr

lemma slopePos {κ x : ℝ} (hk : 1 ≤ κ) (η : ℝ) (hx : 0 < x) : 0 < slope κ η x := by
  have hp : 0 < κ := by linarith
  have hq : 0 ≤ 1-1/κ := sub_nonneg.mpr ((div_le_one hp).mpr hk)
  unfold slope
  positivity

theorem backwardLargest : largestRoot := by
  intro κ η h z hk he hh hz
  let f := fun t => t - h*slope κ η t
  have hf : Continuous f := continuous_id.sub (continuous_const.mul (slopeCont κ η))
  have h0 : f 0 = 0 := by simp [f,slope, he]
  have hp : 0 < κ := by linarith
  have hq : 0 < 1-h/κ := sub_pos.mpr ((div_lt_one hp).mpr hh)
  let b := max (1+η) ((z+h*(1-1/κ))/(1-h/κ))
  have hb : 0 < b := lt_of_lt_of_le (by linarith : 0 < 1+η) (le_max_left _ _)
  have bound : ∀ u ≥ b, f u ≥ z ∧ (b < u → f u > z) := by
    intro u hu
    have hu' := (le_max_left _ _).trans hu
    have h1 : min 1 (max 0 (u-η)) = 1 := min_eq_left (le_max_of_le_right (by linarith))
    have h2 := (div_le_iff₀ hq).mp ((le_max_right _ _).trans hu)
    dsimp [f,slope]
    rw [h1]
    constructor
    · simp only [div_eq_mul_inv] at h2 ⊢; linarith
    intro h3
    have h4 := (div_lt_iff₀ hq).mp (lt_of_le_of_lt (le_max_right _ _) h3)
    simp only [div_eq_mul_inv] at h4 ⊢; linarith
  obtain ⟨v,hv,hvz⟩ := intermediate_value_Icc hb.le hf.continuousOn
    (show z ∈ Set.Icc (f 0) (f b) from ⟨h0.le.trans hz.le, (bound b le_rfl).1⟩)
  let A := Set.Icc 0 b ∩ f ⁻¹' ({z} : Set ℝ)
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  obtain ⟨x,⟨hx,hxz⟩,hmax⟩ := hA.exists_isMaxOn ⟨v,hv,hvz⟩ continuous_id.continuousOn
  change f x = z at hxz
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,hxz,?_⟩
  · intro h
    rw [← h,h0] at hxz
    exact hz.ne hxz
  intro u hu huz
  have hub : u ≤ b := le_of_not_gt (fun h => ((bound u h.le).2 h).ne' huz)
  exact hmax (show u ∈ A from ⟨⟨hu.le,hub⟩,huz⟩)

theorem signedStep : signedIntegral := by
  intro κ η h x z hk _ hx hz he
  have hp := slopePos hk η hx
  have hi : IntervalIntegrable (fun t => 1 / slope κ η t) MeasureTheory.volume z x :=
    (continuousOn_const.div (slopeCont κ η).continuousOn
      fun t ht => (slopePos hk η ((lt_min hz hx).trans_le ht.1)).ne').intervalIntegrable
  have hc : (∫ _ : ℝ in z..x, 1 / slope κ η x) = h := by
    rw [intervalIntegral.integral_const,smul_eq_mul,he]
    field_simp
    <;> ring
  rw [← hc]
  rcases le_total z x with ha|ha
  · apply intervalIntegral.integral_mono_on ha intervalIntegrable_const hi
    intro t ht
    exact one_div_le_one_div_of_le (slopePos hk η (hz.trans_le ht.1)) (slopeMono hk η ht.2)
  conv_lhs => rw [intervalIntegral.integral_symm]
  conv_rhs => rw [intervalIntegral.integral_symm]
  apply neg_le_neg
  apply intervalIntegral.integral_mono_on ha hi.symm intervalIntegrable_const
  intro t ht
  exact one_div_le_one_div_of_le hp (slopeMono hk η ht.1)

end
end Manuscript
