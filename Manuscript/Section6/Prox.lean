-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Convex.Continuous
import Manuscript.Section3.Quadratics

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Moreau
open Filter Topology
variable {d : ℕ} {φ : Space d → ℝ} {x y z w g h : Space d} {κ : ℝ}

def admissible (φ : Space d → ℝ) :=
  ConvexOn ℝ Set.univ φ ∧ φ 0 = 0 ∧ ∀ z, 0 ≤ φ z
def obj (φ : Space d → ℝ) (x z : Space d) := φ z+‖x-z‖^2/2
def value (φ : Space d → ℝ) (x : Space d) := ⨅ z, obj φ x z
def supports (φ : Space d → ℝ) (z g : Space d) := ∀ u, ⟪g,u-z⟫_ℝ ≤ φ u-φ z

lemma attained (ha : admissible φ) (x : Space d) :
    ∃ z, ∀ w, obj φ x z ≤ obj φ x w := by
  have hc : Continuous φ := ha.1.locallyLipschitz.continuous
  have h₀ : (0:Space d) ∈ Metric.closedBall x ‖x‖ := by simp
  obtain ⟨z,hz,hm⟩ := (isCompact_closedBall x ‖x‖).exists_isMinOn ⟨0,h₀⟩
    (show ContinuousOn (obj φ x) _ by unfold obj;fun_prop)
  refine ⟨z,fun w => ?_⟩
  by_cases hw : w ∈ Metric.closedBall x ‖x‖
  · exact hm hw
  apply (hm h₀).trans
  rw [obj,obj,ha.2.1,sub_zero]
  rw [Metric.mem_closedBall,dist_comm,dist_eq_norm] at hw
  linarith [pow_le_pow_left₀ (norm_nonneg _) (not_le.mp hw).le 2,ha.2.2 w]

lemma objSub (φ : Space d → ℝ) (x z w : Space d) :
    obj φ x w-obj φ x z = φ w-φ z-⟪x-z,w-z⟫_ℝ+‖w-z‖^2/2 := by
  rw [obj,obj,show x-w = x-z-(w-z) by abel,norm_sub_sq_real]
  ring

lemma optSupport (ha : admissible φ) (hz : ∀ w, obj φ x z ≤ obj φ x w) :
    supports φ z (x-z) := by
  intro u
  have ht : Tendsto (fun t : ℝ => ⟪x-z,u-z⟫_ℝ - t*‖u-z‖^2/2)
      (𝓝[>] 0) (𝓝 ⟪x-z,u-z⟫_ℝ) := by
    simpa using (show Continuous (fun t : ℝ => ⟪x-z,u-z⟫_ℝ - t*‖u-z‖^2/2) by fun_prop).continuousWithinAt
      (x:=0) (s:=Set.Ioi 0) |>.tendsto
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  have he := ha.1.2 (Set.mem_univ z) (Set.mem_univ u) (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
  rw [smul_eq_mul,smul_eq_mul] at he
  have hv := sub_nonneg.mpr (hz ((1-t) • z+t • u))
  rw [objSub,show (1-t) • z+t • u-z=t • (u-z) by module,
    real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht] at hv
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,hv]

lemma existSupport (ha : admissible φ) (x : Space d) : ∃ z, supports φ z (x-z) := by
  obtain ⟨z,hz⟩ := attained ha x
  exact ⟨z,optSupport ha hz⟩

lemma valEq (hz : supports φ z (x-z)) : value φ x = obj φ x z := by
  apply ciInf_eq_of_forall_ge_of_forall_gt_exists_lt _ (fun _ hw => ⟨z,hw⟩)
  intro u
  rw [← sub_nonneg,objSub]
  linarith [hz u,sq_nonneg ‖u-z‖]

end Moreau

end
end Manuscript
