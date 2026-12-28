-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Manuscript.Section4.Core

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

lemma alphaPos (hw : 1 < W) : 0 < alpha W := by
  unfold alpha
  have := log_pos hw
  positivity

lemma dot (x y : Plane) : ⟪x,y⟫_ℝ = x 0*y 0+x 1*y 1 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]
lemma normSq (x : Plane) : ‖x‖^2 = x 0^2+x 1^2 := by
  rw [← real_inner_self_eq_norm_sq,dot,sq,sq]

lemma combine {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a+b=1) (u v : ℝ) :
    (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
  rw [show a = 1-b by linarith]
  linarith only [mul_nonneg (mul_nonneg hb (show 0 ≤ 1-b by linarith)) (sq_nonneg (u-v))]

theorem convexK (W : ℝ) : Convex ℝ (K W) := by
  intro x hx z hz a b ha hb he
  obtain ⟨hx₀,hx₁,hx₂⟩ := hx
  obtain ⟨hz₀,hz₁,hz₂⟩ := hz
  change 0 ≤ a*x 0+b*z 0 ∧ 0 ≤ a*x 1+b*z 1 ∧
    (max (a*x 0+b*z 0-alpha W) 0)^2+(a*x 1+b*z 1+alpha W)^2 ≤ (1+alpha W)^2
  refine ⟨by positivity,by positivity,?_⟩
  have hu : max (a*x 0+b*z 0-alpha W) 0 ≤ a*max (x 0-alpha W) 0+b*max (z 0-alpha W) 0 := by
    apply max_le _ (by positivity)
    linarith only [congrArg (· * alpha W) he,
      mul_le_mul_of_nonneg_left (le_max_left (x 0-alpha W) 0) ha,
      mul_le_mul_of_nonneg_left (le_max_left (z 0-alpha W) 0) hb]
  have hv : a*x 1+b*z 1+alpha W = a*(x 1+alpha W)+b*(z 1+alpha W) := by
    linarith only [congrArg (· * alpha W) he]
  rw [hv]
  apply (add_le_add ((pow_le_pow_left₀ (le_max_right _ _) hu 2).trans (combine ha hb he _ _))
    (combine ha hb he _ _)).trans
  linarith only [mul_le_mul_of_nonneg_left hx₂ ha,mul_le_mul_of_nonneg_left hz₂ hb,
    congrArg (· * (1+alpha W)^2) he]

lemma supportIff (hg : g ∈ K W) :
    proj W x g ↔ ∀ z ∈ K W, ⟪x-g,z-g⟫_ℝ ≤ 0 := by
  rw [← norm_eq_iInf_iff_real_inner_le_zero (convexK W) hg]
  letI : Nonempty (K W) := ⟨⟨g,hg⟩⟩
  have hb : BddBelow (Set.range fun w : K W => ‖x-w.val‖) :=
    ⟨0,by rintro _ ⟨w,rfl⟩;exact norm_nonneg _⟩
  exact ⟨fun h => le_antisymm (le_ciInf (fun w => h.2 _ w.property)) (ciInf_le hb ⟨g,hg⟩),
    fun he => ⟨hg,fun z hz => he.trans_le (ciInf_le hb ⟨z,hz⟩)⟩⟩

lemma down (hw : 1 < W) (hg : g ∈ K W) (h : ∀ i, 0 ≤ x i ∧ x i ≤ g i) :
    x ∈ K W := by
  have ha := alphaPos hw
  refine ⟨(h 0).1,(h 1).1,le_trans (add_le_add ?_ ?_) hg.2.2⟩
  · exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max (sub_le_sub (h 0).2 le_rfl) le_rfl) _
  exact pow_le_pow_left₀ (add_nonneg (h 1).1 ha.le) (by linarith [(h 1).2]) _

end Arc

end
end Manuscript
