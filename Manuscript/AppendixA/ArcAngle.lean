-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Manuscript.AppendixA.ArcCircle

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

open Filter Topology MeasureTheory
variable {κ a b c d t : ℝ} {u v : ℝ → Plane} {i : Fin 2}

def angle (W : ℝ) (x : Plane) := arctan ((x 0-alpha W)/(x 1+alpha W))
def onArc (W : ℝ) (x : Plane) :=
  alpha W ≤ x 0 ∧ (1+alpha W)^2 ≤ lengthSq W x ∧ foot W x ≠ tip W
lemma radiusPos (hw : 1 < W) (hx : positive x) : 0 < radius W x :=
  sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (add_pos (hx 1) (alphaPos hw))))
lemma radiusSq (W : ℝ) (x : Plane) :
    radius W x ^2 = (x 0-alpha W)^2+(x 1+alpha W)^2 :=
  sq_sqrt (by positivity)
lemma trig (hw : 1 < W) (hx : positive x) :
    sin (angle W x) = (x 0-alpha W)/radius W x ∧
    cos (angle W x) = (x 1+alpha W)/radius W x := by
  have hp := add_pos (hx 1) (alphaPos hw)
  have hr := radiusPos hw hx
  have he : 1+((x 0-alpha W)/(x 1+alpha W))^2 = (radius W x/(x 1+alpha W))^2 := by
    rw [div_pow,div_pow,radiusSq];field_simp;ring
  rw [angle,sin_arctan,cos_arctan,he,Real.sqrt_sq (div_pos hr hp).le]
  constructor <;> field_simp

lemma ray (hw : 1 < W) (hx : positive x) (h : onArc W x) :
    foot W x = circle W ((1+alpha W)*sin (angle W x)) ((1+alpha W)*cos (angle W x)) := by
  have hp := alphaPos hw
  have hu := sub_nonneg.mpr h.1
  have hv := add_pos (hx 1) hp
  have hr := radiusPos hw hx
  have hc := h.2.1
  rw [lengthSq,max_eq_left hu,← radiusSq] at hc
  have he : 1+alpha W ≤ radius W x := le_of_sq_le_sq hc hr.le
  have hg : alpha W*(x 0-alpha W) < sqrt (1+2*alpha W)*(x 1+alpha W) :=
    lt_of_not_ge fun hn => h.2.2 (tipCone hw hx hn)
  have hb : alpha W*radius W x ≤ (1+alpha W)*(x 1+alpha W) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hq := pow_le_pow_left₀ (mul_nonneg hp.le hu) hg.le 2
    rw [mul_pow,mul_pow,sq_sqrt (by positivity)] at hq
    rw [mul_pow,radiusSq]
    linarith only [hq]
  apply radialFoot (c:=radius W x/(1+alpha W)) hw
  · rw [(trig hw hx).1];positivity
  · rw [(trig hw hx).2,← mul_div_assoc,le_div_iff₀ hr];exact hb
  · rw [mul_pow,mul_pow,← mul_add,sin_sq_add_cos_sq,mul_one]
  · exact (one_le_div (by positivity)).mpr he
  · rw [(trig hw hx).1];field_simp
  rw [(trig hw hx).2];field_simp

lemma crossAngle (hw : 1 < W) (hx : positive x) (h : onArc W x) (κ : ℝ) :
    velocity W κ x 0*(x 1+alpha W)-velocity W κ x 1*(x 0-alpha W) =
      alpha W*((x 0-alpha W)+(x 1+alpha W)) := by
  have hr := radiusPos hw hx
  rw [coordVel,coordVel,ray hw hx h,(trig hw hx).1,(trig hw hx).2]
  simp only [circle,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one]
  ring

end Arc

end
end Manuscript
