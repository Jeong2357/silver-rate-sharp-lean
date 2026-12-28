-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.ArcGrowth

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

lemma smallRadius (h : wide W κ) (ha : 0 < a)
    (hl : log a ≤ log (5*log W)+log W/4+5) : a < √W/2 := by
  have hp := log_pos h.1
  have hh := exp_le_exp.mpr hl
  rw [exp_log ha,exp_add,exp_add,exp_log (by positivity : 0 < 5*log W)] at hh
  have he : exp 5 ≤ 243 := by
    rw [show (5:ℝ) = ↑(5:ℕ)*1 by norm_num,exp_nat_mul]
    exact (pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9] : exp 1 ≤ 3) 5).trans
      (by norm_num)
  have hu : 5*log W*243 < exp (log W/4)/2 := by
    rw [show log W/4 = log W/8+log W/8 by ring,exp_add]
    nlinarith [h.2.1,add_one_le_exp (log W/8)]
  rw [Real.sqrt_eq_rpow,rpow_def_of_pos (zero_lt_one.trans h.1),
    show log W*(1/2)=log W/4+log W/4 by ring,exp_add]
  linarith only [hh,mul_le_mul_of_nonneg_left he
    (show 0 ≤ 5*log W*exp (log W/4) by positivity),mul_lt_mul_of_pos_right hu (exp_pos (log W/4))]

lemma onCurveBound (h : wide W κ) (hu : path W κ u) (h₀ : u 0 = start W)
    (hn : foot W (u b) ≠ tip W) : ‖u b‖ ≤ √W := by
  obtain ⟨hl,_,he⟩ := switchSize h hu h₀
  rcases le_or_gt b (switchAt W) with hb|hb
  · exact he _ hb
  have hk := h.1.le.trans h.2.2
  have hp : positive (u 0) := by rw [h₀];exact startPos h.1
  have hx := staysPositive h.1 hk hu hp
  have hh := squareRoom h
  have hr : radius W (u b) ≤ √W := by
    by_contra! hn'
    have hc : Continuous (fun t => radius W (u t)) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      exact (radialDiff h.1 hu (hx t)).continuousAt
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hb.le hc.continuousOn
      (show √W ∈ Set.Icc (radius W (u (switchAt W))) (radius W (u b)) from
        ⟨by linarith [h.2.1],hn'.le⟩)
    change radius W (u t) = √W at he
    have hn'' := (alongArc h hu h₀ hn ht).1.2.2
    have hf := smallRadius h (radiusPos h.1 (hx t)) (growthBound h hu h₀ hn'' ht.1 he.le)
    linarith [h.2.1]
  have hq := smallRadius h (radiusPos h.1 (hx b)) (growthBound h hu h₀ hn hb.le hr)
  linarith [toNorm h.1 (hx b),(switchBounds h).2.1,h.2.1]

end Arc

end
end Manuscript
