-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.SwitchArc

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

lemma toNorm (hw : 1 < W) (hx : positive x) :
    ‖x‖ ≤ radius W x+2*alpha W := by
  have hp := alphaPos hw
  have hr := radiusPos hw hx
  have hu : x 0-alpha W ≤ radius W x := by
    nlinarith [radiusSq W x,sq_nonneg (x 1+alpha W)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [normSq]
  nlinarith [radiusSq W x,hx 1]

def rate (W : ℝ) := (log W+20)/(2*π)
lemma ratePos (hw : 1 < W) : 0 < rate W := by
  have := log_pos hw
  unfold rate;positivity

lemma speedLimit (h : wide W κ) (hx : positive x) (hr : radius W x ≤ √W) :
    ‖velocity W κ x‖ ≤ rate W*alpha W := by
  obtain ⟨ha,hb,_⟩ := switchBounds h
  have hh := squareRoom h
  have hw := zero_lt_one.trans h.1
  have hp := log_pos h.1
  have hk := hw.trans_le h.2.2
  have hn : ‖x‖ ≤ 2*√W := by linarith [toNorm h.1 hx,h.2.1]
  have he : 1/κ*‖x‖ ≤ 2/log W := by
    rw [one_div,inv_mul_eq_div,div_le_div_iff₀ hk hp]
    nlinarith [mul_le_mul hn (show log W ≤ √W by linarith) hp.le (by positivity),
      sq_sqrt hw.le,h.2.2]
  have hu : 1+2*alpha W+2/log W ≤ rate W*alpha W := by
    rw [rate,alpha]
    have := pi_pos
    field_simp
    linarith [pi_lt_four]
  apply le_trans _ hu
  rw [velocity,planeGrad]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hk),
    abs_of_nonneg (Moreau.coeff (h.1.le.trans h.2.2))]
  linarith [normK h.1 (footProj h.1 x).1,
    mul_nonneg (one_div_pos.mpr hk).le (norm_nonneg (foot W x))]

def radialRate (W κ : ℝ) (x : Plane) :=
  ((x 0-alpha W)*velocity W κ x 0+(x 1+alpha W)*velocity W κ x 1)/radius W x

lemma radialDiff (hw : 1 < W) (hu : path W κ u) (hx : positive (u t)) :
    HasDerivAt (fun z => radius W (u z)) (radialRate W κ (u t)) t := by
  have he := (radiusPos hw hx).ne'
  have h := ((((coordDiff hu 0 t).sub_const (alpha W)).pow 2).add
    (((coordDiff hu 1 t).add_const (alpha W)).pow 2)).sqrt
    (by change (u t 0-alpha W)^2+(u t 1+alpha W)^2 ≠ 0;rw [← radiusSq];exact pow_ne_zero 2 he)
  convert! h using 1
  unfold radialRate radius
  norm_num
  ring

lemma radialLimit (hw : 1 < W) (hx : positive x) (κ : ℝ) :
    radialRate W κ x ≤ ‖velocity W κ x‖ := by
  have hp := radiusPos hw hx
  rw [radialRate,div_le_iff₀ hp]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,normSq,radiusSq]
  linarith only [sq_nonneg ((x 0-alpha W)*velocity W κ x 1-(x 1+alpha W)*velocity W κ x 0)]

end Arc

end
end Manuscript
