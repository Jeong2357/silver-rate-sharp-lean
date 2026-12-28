-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Errors

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open MeasureTheory

lemma intPower {s b : ℝ} (hs : 1 ≤ s) (hb : s ≤ b) :
    IntervalIntegrable (fun y : ℝ => y^((-6:ℝ)/5)) volume s b ∧
    (∫ y in s..b, y^((-6:ℝ)/5)) ≤ 5*s^((-1:ℝ)/5) := by
  have hh : (0:ℝ) ∉ Set.uIcc s b := by
    rw [Set.uIcc_of_le hb]
    exact fun h => (zero_lt_one.trans_le hs).not_ge h.1
  have hp := (zero_lt_one.trans_le hs).trans_le hb
  refine ⟨intervalIntegral.intervalIntegrable_rpow (Or.inr hh),?_⟩
  rw [integral_rpow (Or.inr ⟨by norm_num,hh⟩),show (-6:ℝ)/5+1=(-1:ℝ)/5 by norm_num]
  linarith [rpow_pos_of_pos hp ((-1:ℝ)/5)]

lemma intExp {s H : ℝ} (hH : 0 < H) :
    IntervalIntegrable (fun y => (X y/H)^((1:ℝ)/30)) volume s (log H) ∧
    (∫ y in s..log H, (X y/H)^((1:ℝ)/30)) ≤ 30 := by
  have he : (fun y => (X y/H)^((1:ℝ)/30)) =
      fun y => exp (y * (1/30)) / exp (log H * (1/30)) := by
    ext y
    rw [X,rpow_def_of_pos (div_pos (exp_pos _) hH),log_div (exp_pos _).ne' hH.ne',
      log_exp,sub_mul,exp_sub]
  rw [he]
  refine ⟨Continuous.intervalIntegrable (by fun_prop) _ _,?_⟩
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_right _
    (by norm_num : (1:ℝ)/30≠0),integral_exp,smul_eq_mul,div_le_iff₀ (exp_pos _)]
  linarith [exp_pos (s*(1/30))]

lemma remainderSmall {D : Data} {B M a : ℝ} (hd : D.std B M) (ha : 0 < a)
    (h₁ : exp (exp a) ≤ M) (h₂ : exp a ≤ M) (h₃ : a^2 ≤ M) :
    0 ≤ remainder D ∧ remainder D ≤ 3/a := by
  obtain ⟨hH,hκ,hN⟩ := hd.2.2.2.2.1
  have ha' := (le_log_iff_exp_le hd.2.1).mpr (h₁.trans hH)
  have h₄ := (le_log_iff_exp_le ((exp_pos a).trans_le ha')).mpr ha'
  have h₅ := (le_log_iff_exp_le ((exp_pos a).trans_le (h₂.trans hκ))).mpr (h₂.trans hκ)
  have h₆ := Real.le_sqrt_of_sq_le (h₃.trans hN)
  have h₇ := ha.trans_le h₄
  have h₈ := ha.trans_le h₅
  have h₉ := ha.trans_le h₆
  unfold remainder
  refine ⟨by positivity,?_⟩
  rw [show 3/a = 1/a+1/a+1/a by ring]
  linarith [one_div_le_one_div_of_le ha h₄, one_div_le_one_div_of_le ha h₅,
    one_div_le_one_div_of_le ha h₆]

theorem errorIntegral {D : Data} {s : ℝ} (hs : 1 ≤ s) (hh : s ≤ log D.H) (hH : 0 < D.H)
    (hr : 0 ≤ remainder D) :
    IntervalIntegrable (errorTerm D) volume s (log D.H) ∧
    (∫ y in s..log D.H, errorTerm D y) ≤ 5*s^((-1:ℝ)/5)+30*remainder D := by
  obtain ⟨hI,hp⟩ := intPower hs hh
  obtain ⟨hJ,hq⟩ := intExp (s:=s) hH
  refine ⟨hI.add (hJ.mul_const _),?_⟩
  change (∫ y in s..log D.H, y^((-6:ℝ)/5)+(X y/D.H)^((1:ℝ)/30)*remainder D) ≤ _
  rw [intervalIntegral.integral_add hI (hJ.mul_const _),intervalIntegral.integral_mul_const]
  exact add_le_add hp (mul_le_mul_of_nonneg_right hq hr)

lemma centralFromUniform {B : ℝ} {f : Data → ℝ → Prop} (hu : uniformAt B f) :
    centralAt B f := by
  obtain ⟨s,hs,M,hM,h⟩ := hu
  refine ⟨s+1,by linarith,M,hM,?_⟩
  intro D hd t ht y hy
  have ht' : 1 < t := by linarith [hy.1,hy.2]
  have hh : exp t < D.H := by
    rw [← ht.2]
    exact lt_mul_of_one_lt_right (exp_pos _) (one_lt_pow₀ ht' (by decide : (32:ℕ) ≠ 0))
  exact h D hd y (by linarith [hy.1]) (hy.2.trans_lt ((lt_log_iff_exp_lt hd.2.1).mpr hh))

end
end Manuscript
