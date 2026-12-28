-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Padding

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open MeasureTheory Filter Topology
def logAvg (a u : ℝ) := (∫ t in a..1,log (1-t*u))/(1-a)

variable {a : ℝ}
lemma logAvgCont (ha : 0 < a) (ha' : a < 1) : Continuous (logAvg a) := by
  rw [continuous_iff_continuousAt]
  intro b
  by_cases hb : b = 0
  · subst b
    have h₁ : ContinuousAt (fun u : ℝ => log (1-|u|)) 0 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    have h₂ : ContinuousAt (fun u : ℝ => log (1+|u|)) 0 :=
      ContinuousAt.log (by fun_prop) (by norm_num)
    have hn : logAvg a 0 = 0 := by simp [logAvg]
    have hs : ∀ᶠ u : ℝ in 𝓝 0, log (1-|u|) ≤ logAvg a u ∧ logAvg a u ≤ log (1+|u|) := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds
        (show |(0:ℝ)| < 1 by norm_num))] with u hu
      have hp (t : ℝ) (ht : t ∈ Set.Icc a 1) : 1-|u| ≤ 1-t*u ∧ 1-t*u ≤ 1+|u| := by
        have he : |t*u| ≤ |u| := by
          rw [abs_mul,abs_of_pos (ha.trans_le ht.1)]
          exact mul_le_of_le_one_left (abs_nonneg _) ht.2
        constructor <;> linarith [abs_le.mp he]
      have hr : 0 < 1-|u| := sub_pos.mpr hu
      have hl := intervalIntegral.integral_mono_on ha'.le intervalIntegrable_const
        (Kernel.affineLog u a 1) (fun t ht => log_le_log hr (hp t ht).1)
      have hh := intervalIntegral.integral_mono_on ha'.le (Kernel.affineLog u a 1)
        intervalIntegrable_const (fun t ht => log_le_log (hr.trans_le (hp t ht).1) (hp t ht).2)
      rw [intervalIntegral.integral_const,smul_eq_mul] at hl hh
      unfold logAvg
      rw [le_div_iff₀ (sub_pos.mpr ha'),div_le_iff₀ (sub_pos.mpr ha')]
      constructor <;> linarith only [hl,hh]
    rw [ContinuousAt,hn]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ _ (hs.mono fun _ h => h.1) (hs.mono fun _ h => h.2)
    · simpa using h₁.tendsto
    simpa using h₂.tendsto
  let f := fun u : ℝ => u⁻¹ * ((1-a*u)*log (1-a*u)-(1-1*u)*log (1-1*u)-(1-a*u)+(1-1*u))/(1-a)
  have h : ContinuousAt f b := by
    have h₁ := continuous_mul_log.comp (show Continuous (fun u : ℝ => 1-a*u) by fun_prop)
    have h₂ := continuous_mul_log.comp (show Continuous (fun u : ℝ => 1-1*u) by fun_prop)
    unfold f
    exact ((continuousAt_id.inv₀ hb).mul (((h₁.continuousAt.sub h₂.continuousAt).sub
      (by fun_prop)).add (by fun_prop))).div_const _
  apply h.congr
  filter_upwards [eventually_ne_nhds hb] with u hu
  rw [logAvg,intervalIntegral.integral_comp_mul_right (fun x => log (1-x)) hu,
    intervalIntegral.integral_comp_sub_left log 1,integral_log,smul_eq_mul]

lemma logAvgInf (ha : 0 < a) (ha' : a < 1) : Tendsto (logAvg a) (cocompact ℝ) atTop := by
  apply tendsto_atTop.mpr
  intro B
  filter_upwards [(tendsto_norm_cocompact_atTop (E:=ℝ)).eventually
    (eventually_ge_atTop ((exp B+1)/a))] with u hu
  rw [Real.norm_eq_abs,div_le_iff₀ ha] at hu
  have hh := intervalIntegral.integral_mono_on ha'.le (intervalIntegrable_const (c:=B))
    (Kernel.affineLog u a 1) (fun t ht => by
      rw [← log_abs,← exp_le_exp,exp_log]
      · have he : |t*u| = t*|u| := by rw [abs_mul,abs_of_pos (ha.trans_le ht.1)]
        linarith [mul_le_mul_of_nonneg_right ht.1 (abs_nonneg u),abs_sub_abs_le_abs_sub (t*u) 1,
          abs_sub_comm (t*u) 1,abs_one (α:=ℝ)]
      have he : |t*u| = t*|u| := by rw [abs_mul,abs_of_pos (ha.trans_le ht.1)]
      linarith [mul_le_mul_of_nonneg_right ht.1 (abs_nonneg u),abs_sub_abs_le_abs_sub (t*u) 1,
        abs_sub_comm (t*u) 1,abs_one (α:=ℝ),exp_pos B])
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  rw [logAvg,le_div_iff₀ (sub_pos.mpr ha'),mul_comm]
  exact hh

end
end Manuscript
