-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.ArcAngle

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

def turnRate (W : ℝ) (x : Plane) :=
  alpha W*(cos (angle W x)+sin (angle W x))/radius W x

lemma turnBound (hw : 1 < W) (hx : positive x) (h : onArc W x) :
    0 ≤ sin (angle W x) ∧ 0 ≤ cos (angle W x) ∧ alpha W ≤ radius W x*turnRate W x ∧
      0 < turnRate W x := by
  have ha := alphaPos hw
  have hr := radiusPos hw hx
  have hs : 0 ≤ sin (angle W x) := (trig hw hx).1.ge.trans' (div_nonneg (sub_nonneg.mpr h.1) hr.le)
  have hc : 0 < cos (angle W x) := (div_pos (add_pos (hx 1) ha) hr).trans_eq (trig hw hx).2.symm
  have hh : 1 ≤ cos (angle W x)+sin (angle W x) := by
    nlinarith [sin_sq_add_cos_sq (angle W x)]
  unfold turnRate
  rw [mul_div_cancel₀ _ hr.ne']
  exact ⟨hs,hc.le,le_mul_of_one_le_right ha.le hh,by positivity⟩

theorem angleStep (hw : 1 < W) (hu : path W κ u) (hx : positive (u t)) (h : onArc W (u t)) :
    HasDerivAt (fun y => angle W (u y)) (turnRate W (u t)) t ∧
    radius W (u t)*turnRate W (u t) =
      velocity W κ (u t) 0*cos (angle W (u t))-velocity W κ (u t) 1*sin (angle W (u t)) ∧
    radius W (u t)*turnRate W (u t) =
      alpha W*(cos (angle W (u t))+sin (angle W (u t))) := by
  have hr := radiusPos hw hx
  have hp := add_pos (hx 1) (alphaPos hw)
  have he := crossAngle hw hx h κ
  have hs := (trig hw hx).1
  have hc := (trig hw hx).2
  refine ⟨?_,?_,by rw [turnRate,mul_div_cancel₀ _ hr.ne']⟩
  · have hd := (((coordDiff hu 0 t).sub_const (alpha W)).div
      ((coordDiff hu 1 t).add_const (alpha W)) hp.ne').arctan
    convert! hd using 1
    simp only [turnRate,hs,hc,Pi.div_apply]
    rw [show 1+((u t 0-alpha W)/(u t 1+alpha W))^2 =
      (radius W (u t)/(u t 1+alpha W))^2 by
        rw [div_pow,div_pow,radiusSq];field_simp;ring]
    field_simp
    <;> linarith only [he]
  rw [turnRate,mul_div_cancel₀ _ hr.ne',hs,hc,← mul_div_assoc,← mul_div_assoc,← sub_div,he]
  ring

end Arc

end
end Manuscript
