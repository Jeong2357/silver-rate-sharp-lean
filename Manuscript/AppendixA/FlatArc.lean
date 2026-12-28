-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Real.Pi.Bounds
import Manuscript.AppendixA.TangentStep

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

def start (W : ℝ) : Plane := WithLp.toLp 2 ![1/W,1]
def switchAt (W : ℝ) := log (alpha W*W)
def wide (W κ : ℝ) := 1 < W ∧ 1000000000 ≤ log W ∧ W ≤ κ
def e₀ : Plane := WithLp.toLp 2 ![1,0]
def e₁ : Plane := WithLp.toLp 2 ![0,1]
def flat (W κ t : ℝ) := (exp t/W) • e₀ + (1+κ*(exp (t/κ)-1)) • e₁

lemma flatEq (W κ t : ℝ) :
    flat W κ t 0 = exp t/W ∧ flat W κ t 1 = 1+κ*(exp (t/κ)-1) := by
  simp [flat,e₀,e₁]

lemma startPos (hw : 1 < W) : positive (start W) := by
  have hp : 0 < W := by linarith
  intro i
  fin_cases i
  · exact one_div_pos.mpr hp
  exact one_pos

lemma switchBounds (h : wide W κ) :
    0 < alpha W ∧ alpha W ≤ 1 ∧ 0 ≤ switchAt W ∧ switchAt W ≤ log W ∧ 1/W ≤ alpha W := by
  have hp := zero_lt_one.trans h.1
  have ha := alphaPos h.1
  have hb := log_pos h.1
  have hu : alpha W ≤ 1 := (div_le_one hb).mpr (by linarith [pi_lt_four,h.2.1])
  have hv : 1 ≤ alpha W*W := by
    rw [alpha,div_mul_eq_mul_div,le_div_iff₀ hb]
    nlinarith [pi_gt_three,log_le_sub_one_of_pos hp]
  exact ⟨ha,hu,log_nonneg hv,log_le_log (mul_pos ha hp) (mul_le_of_le_one_left hp.le hu),
    (div_le_iff₀ hp).mpr hv⟩

lemma flatPart (h : wide W κ) (ht : t ∈ Set.Icc 0 (switchAt W)) :
    positive (flat W κ t) ∧ flat W κ t 0 ≤ alpha W ∧ 1 ≤ flat W κ t 1 ∧
      foot W (flat W κ t) = WithLp.toLp 2 ![flat W κ t 0,1] := by
  have hw := zero_lt_one.trans h.1
  have hk := hw.trans_le h.2.2
  obtain ⟨ha,_,_,_,_⟩ := switchBounds h
  have hx : flat W κ t 0 ≤ alpha W := by
    rw [(flatEq ..).1,div_le_iff₀ hw]
    exact (le_log_iff_exp_le (mul_pos ha hw)).mp ht.2
  have hy : 1 ≤ flat W κ t 1 := by
    rw [(flatEq ..).2]
    exact le_add_of_nonneg_right (mul_nonneg hk.le (sub_nonneg.mpr
      (one_le_exp (div_nonneg ht.1 hk.le))))
  have hp : positive (flat W κ t) := by
    intro i
    fin_cases i
    · exact (flatEq W κ t).1.symm ▸ div_pos (exp_pos _) hw
    exact zero_lt_one.trans_le hy
  exact ⟨hp,hx,hy,topFoot h.1 hp hx (by unfold lengthSq;nlinarith [sq_nonneg (max (flat W κ t 0-alpha W) 0)])⟩

lemma flatSol (h : wide W κ) (ht : t ∈ Set.Icc 0 (switchAt W)) :
    HasDerivAt (flat W κ) (velocity W κ (flat W κ t)) t := by
  have he := ((hasDerivAt_exp t).div_const W).smul_const e₀
  have hh := (((((hasDerivAt_id' t).div_const κ).exp.sub_const 1).const_mul κ).const_add 1).smul_const e₁
  have hk := (zero_lt_one.trans h.1).trans_le h.2.2
  convert! he.add hh using 1
  ext i
  rw [coordVel,(flatPart h ht).2.2.2]
  fin_cases i <;> simp [flat,e₀,e₁] <;> field_simp <;> ring

end Arc

end
end Manuscript
