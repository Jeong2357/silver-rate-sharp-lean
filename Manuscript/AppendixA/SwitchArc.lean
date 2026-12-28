-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Complex.ExponentialBounds
import Manuscript.AppendixA.FlatArc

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

lemma switchPoint (h : wide W κ) (hu : path W κ u) (h₀ : u 0 = start W) :
    u (switchAt W) 0 = alpha W ∧ 1 ≤ u (switchAt W) 1 ∧
    u (switchAt W) 1 ≤ 1+3*log W := by
  obtain ⟨ha,_,hs,hl,_⟩ := switchBounds h
  have hw := zero_lt_one.trans h.1
  have hk := hw.trans_le h.2.2
  have he : u (switchAt W) = flat W κ (switchAt W) := by
    apply continueRight h.1 (h.1.le.trans h.2.2) hu hs _ (fun _ hz => flatSol h hz)
    rw [h₀]
    ext i
    fin_cases i <;> simp [flat,start,e₀,e₁]
  rw [he]
  refine ⟨?_,(flatPart h (Set.right_mem_Icc.mpr hs)).2.2.1,?_⟩
  · rw [(flatEq ..).1,switchAt,exp_log (mul_pos ha hw),mul_div_cancel_right₀ _ hw.ne']
  rw [(flatEq ..).2]
  have hv : switchAt W/κ ≤ 1 := (div_le_one hk).mpr (by
    linarith [h.2.2,log_le_sub_one_of_pos hw])
  have hb : exp (switchAt W/κ) ≤ 3 := by linarith [exp_le_exp.mpr hv,exp_one_lt_d9]
  have hh (z : ℝ) : exp z-1 ≤ z*exp z := by
    have H := mul_le_mul_of_nonneg_right (add_one_le_exp (-z)) (exp_pos z).le
    rw [← exp_add,neg_add_cancel,exp_zero] at H
    linarith
  have ht := mul_le_mul_of_nonneg_left (hh (switchAt W/κ)) hk.le
  rw [← mul_assoc,mul_div_cancel₀ _ hk.ne'] at ht
  linarith [mul_le_mul_of_nonneg_left hb hs]

lemma squareRoom (h : wide W κ) : 50*log W < √W := by
  rw [Real.sqrt_eq_rpow,rpow_def_of_pos (zero_lt_one.trans h.1),
    show log W*(1/2)=log W/4+log W/4 by ring,exp_add]
  nlinarith [h.2.1,add_one_le_exp (log W/4)]

lemma switchSize (h : wide W κ) (hu : path W κ u) (h₀ : u 0 = start W) :
    radius W (u (switchAt W)) ≤ 5*log W ∧
    (1+alpha W)^2 ≤ lengthSq W (u (switchAt W)) ∧
    ∀ t ≤ switchAt W, ‖u t‖ ≤ √W := by
  obtain ⟨hx,hy,hb⟩ := switchPoint h hu h₀
  obtain ⟨ha,ha',_⟩ := switchBounds h
  have hs := squareRoom h
  have hl := h.2.1
  have hp : positive (u 0) := by rw [h₀]; exact startPos h.1
  have hk := h.1.le.trans h.2.2
  refine ⟨?_,?_,?_⟩
  · rw [radius,hx,sub_self,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq (by linarith)]
    linarith
  · rw [lengthSq,hx,sub_self,max_self]
    nlinarith
  intro t ht
  have h₁ : u t 0 ≤ alpha W := ((strictCoord h.1 hk hu hp 0).monotone ht).trans_eq hx
  have h₂ : u t 1 ≤ 1+3*log W := ((strictCoord h.1 hk hu hp 1).monotone ht).trans hb
  have hv := staysPositive h.1 hk hu hp t
  apply le_trans (b:=u t 0+u t 1)
  · apply le_of_sq_le_sq _ (add_pos (hv _) (hv _)).le
    rw [normSq]
    nlinarith [hv 0,hv 1]
  linarith

end Arc

end
end Manuscript
