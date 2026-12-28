-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Prox

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Moreau
open Filter Topology
variable {d : ℕ} {φ : Space d → ℝ} {x y z w g h : Space d} {κ : ℝ}

lemma lipschitz (hz : supports φ z (x-z)) (hw : supports φ w (y-w)) :
    ‖(x-z)-(y-w)‖ ≤ ‖x-y‖ := by
  have hu : 0 ≤ ⟪(x-z)-(y-w),z-w⟫_ℝ := by
    have h₁ := hz w
    have h₂ := hw z
    rw [inner_sub_right] at h₁ h₂
    rw [inner_sub_left,inner_sub_right,inner_sub_right]
    linarith
  apply le_of_sq_le_sq _ (norm_nonneg _)
  conv_rhs => rw [show x-y = (x-z-(y-w))+(z-w) by abel,norm_add_sq_real]
  linarith [sq_nonneg ‖z-w‖]

lemma lower (hz : supports φ z (x-z)) (y w : Space d) :
    ⟪x-z,y-x⟫_ℝ ≤ obj φ y w - value φ x := by
  have hu := hz w
  have hh := sq_nonneg ‖y-w-(x-z)‖
  rw [norm_sub_sq_real,real_inner_comm,inner_sub_right] at hh
  rw [valEq hz,obj,obj,inner_sub_right]
  rw [inner_sub_right] at hu
  have he : ‖x-z‖^2 = ⟪x-z,x⟫_ℝ-⟪x-z,z⟫_ℝ := by
    rw [← inner_sub_right,real_inner_self_eq_norm_sq]
  linarith only [hu,hh,he]

lemma lowerVal (ha : admissible φ) (hz : supports φ z (x-z)) (y : Space d) :
    ⟪x-z,y-x⟫_ℝ ≤ value φ y-value φ x := by
  obtain ⟨w,hw⟩ := existSupport ha y
  rw [valEq hw]
  exact lower hz y w

lemma upperVal (ha : admissible φ) (hz : supports φ z (x-z)) (y : Space d) :
    value φ y-value φ x-⟪x-z,y-x⟫_ℝ ≤ ‖y-x‖^2/2 := by
  have hb : BddBelow (Set.range (obj φ y)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨w,rfl⟩
    exact add_nonneg (ha.2.2 w) (by positivity)
  have hh : value φ y ≤ obj φ y z := ciInf_le hb z
  rw [valEq hz]
  unfold obj at *
  rw [show y-z=x-z+(y-x) by abel,norm_add_sq_real] at hh
  linarith

lemma grad (ha : admissible φ) (hz : supports φ z (x-z)) :
    HasGradientAt (value φ) (x-z) x := by
  rw [hasGradientAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0:Space d) hc] with t ht
  rw [Metric.mem_ball,dist_zero_right] at ht
  have hl := lowerVal ha hz (x+t)
  have hu := upperVal ha hz (x+t)
  rw [add_sub_cancel_left] at hl hu
  change ‖value φ (x+t)-value φ x-⟪x-z,t⟫_ℝ‖ ≤ _
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hl)]
  nlinarith [mul_le_mul_of_nonneg_right ht.le (norm_nonneg t)]

lemma convexVal (ha : admissible φ) : ConvexOn ℝ Set.univ (value φ) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha' hb' hab
  let w := a • x+b • y
  obtain ⟨z,hz⟩ := existSupport ha w
  have he : a*⟪w-z,x-w⟫_ℝ+b*⟪w-z,y-w⟫_ℝ = 0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,
      show a • (x-w)+b • (y-w) = 0 by rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]; exact sub_self w,
      inner_zero_right]
  change value φ w ≤ a*value φ x+b*value φ y
  linarith only [he,mul_le_mul_of_nonneg_left (lowerVal ha hz x) ha',
    mul_le_mul_of_nonneg_left (lowerVal ha hz y) hb',congrArg (· * value φ w) hab]

end Moreau

end
end Manuscript
