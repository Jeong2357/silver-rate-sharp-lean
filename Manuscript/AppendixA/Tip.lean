-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.ArcProjection

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

def after (W κ : ℝ) (x : Plane) (t : ℝ) :=
  tip W + exp (t/κ) • (x-tip W) + (κ*(exp (t/κ)-1)) • tip W

lemma afterZero (W κ : ℝ) (x : Plane) : after W κ x 0 = x := by
  simp [after]

theorem stays {κ t : ℝ} (hw : 1 < W) (hk : 0 < κ) (ht : 0 ≤ t)
    (hx : proj W x (tip W)) : proj W (after W κ x t) (tip W) := by
  apply (supportIff hx.1).mpr
  intro z hz
  have hr : ⟪tip W,z-tip W⟫_ℝ ≤ 0 := by
    rw [dot]
    change (alpha W+sqrt (1+2*alpha W))*(z 0-(alpha W+sqrt (1+2*alpha W))) + 0*(z 1-0) ≤ 0
    rw [zero_mul,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hx.1.1 (sub_nonpos.mpr (rightmost hw hz))
  have hs := (supportIff hx.1).mp hx z hz
  have he : 0 ≤ exp (t/κ)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  rw [after,add_assoc,add_sub_cancel_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hs)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk.le he) hr)

theorem afterODE {κ : ℝ} (hk : 0 < κ) (W : ℝ) (x : Plane) (t : ℝ) :
    HasDerivAt (after W κ x) (planeGrad κ (after W κ x t) (tip W)) t := by
  have he := ((hasDerivAt_id' t).div_const κ).exp
  have hh := ((he.smul_const (x-tip W)).const_add (tip W)).add
    (((he.sub_const 1).const_mul κ).smul_const (tip W))
  convert! hh using 1
  unfold planeGrad after
  simp only [smul_add,smul_smul]
  rw [show 1/κ*(κ*(exp (t/κ)-1)) = exp (t/κ)-1 by field_simp,
    show κ*(exp (t/κ)*(1/κ)) = exp (t/κ) by field_simp]
  module

lemma downTip {u : Plane} (hx : proj W x (tip W)) (hu : u 0 = x 0)
    (hv : u 1 ≤ x 1) : proj W u (tip W) := by
  apply (supportIff hx.1).mpr
  intro z hz
  apply le_trans _ ((supportIff hx.1).mp hx z hz)
  rw [dot,dot]
  simp only [PiLp.sub_apply,hu]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (sub_le_sub hv le_rfl)
    (sub_nonneg.mpr (show tip W 1 ≤ z 1 from hz.2.1)))

end Arc

end
end Manuscript
