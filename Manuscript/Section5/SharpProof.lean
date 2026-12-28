-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.Quadratic

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma deviationShift (a b η : ℝ) (he : 0 ≤ η) (he' : η ≤ 1) :
    dev a b ≤ dev (a+η) (b+η) + 6*η^r := by
  have he₀ : η ≤ η^r := by
    rcases he.eq_or_lt with h|h
    · rw [← h,zero_rpow r_pos.ne']
    simpa using Real.rpow_le_rpow_of_exponent_ge h he' r_lt_one.le
  unfold dev
  let u := a+η-rho
  let v := b+η-rho
  rcases le_total 1 (u^2+v^2) with h|h
  · rw [min_eq_left h]
    linarith [min_le_left 1 ((a-rho)^2+(b-rho)^2)]
  rw [min_eq_right h]
  apply le_trans (min_le_right _ _)
  have hu : -1 ≤ u := by nlinarith [sq_nonneg v]
  have hv : -1 ≤ v := by nlinarith [sq_nonneg u]
  dsimp [u,v] at *
  nlinarith

theorem sharp : MergeInequality := by
  obtain ⟨c,hc,h⟩ := Sharp.unshifted
  refine ⟨c,hc,2*gamma+6*c,by have := gamma_pos; positivity,?_⟩
  intro a b η ha hb he he' ha' hb'
  have hz : 0 < a+b+1+η := by linarith
  have ht := h _ _ (a+b+1+η) ha' hb' (by linarith) (by linarith)
  have hm := rpow_le_rpow (by linarith : 0 ≤ a+b+1) (le_add_of_nonneg_right he) r_pos.le
  have h1 := rpow_add_le_add_rpow ha he r_pos.le r_lt_one.le
  have h2 := rpow_add_le_add_rpow hb he r_pos.le r_lt_one.le
  rw [log_div hz.ne' (mul_pos ha' hb').ne',log_mul ha'.ne' hb'.ne']
  unfold f₀ at ht
  linarith only [ht,mul_le_mul_of_nonneg_left hm gamma_pos.le,
    mul_le_mul_of_nonneg_left h1 gamma_pos.le,mul_le_mul_of_nonneg_left h2 gamma_pos.le,
    mul_le_mul_of_nonneg_left (deviationShift a b η he he') hc.le]

lemma scaledLog {t : ℝ} (ht : 0 < t) : log t ≤ p*(t^r-1) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (rpow_pos_of_pos ht r)) p_pos.le
  rw [log_rpow ht,← mul_assoc,pr,one_mul] at h
  exact h

theorem oneInterval : singleInterval := by
  intro S x h z hS hx hxh hz
  constructor
  · have h₁ := log_le_log (div_pos (by linarith : 0<S+z) (hx.trans_le hxh))
      (div_le_div_of_nonneg_left (by linarith : 0 ≤ S+z) hx hxh)
    have h₂ := h₁.trans (scaledLog (div_pos (by linarith) hx))
    rw [div_rpow (by linarith : 0 ≤ S+z) hx.le] at h₂
    have h₃ := mul_le_mul_of_nonneg_left h₂ (rpow_pos_of_pos hx r).le
    rw [mul_left_comm _ p, mul_sub, mul_div_cancel₀ _ (rpow_pos_of_pos hx r).ne'] at h₃
    linarith
  have hh := rpow_add_le_add_rpow hS hz.le r_pos.le r_lt_one.le
  linarith [mul_le_mul_of_nonneg_left hh p_pos.le,
    mul_le_mul_of_nonneg_right gamma_gt.le (rpow_nonneg hS r)]

end
end Manuscript
