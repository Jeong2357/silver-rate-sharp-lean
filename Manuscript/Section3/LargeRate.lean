-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.RateBound

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma largeRate (counting : CountBound) {β : ℝ} (hb : 0 < β) (hb' : β < 1) :
    ∃ B > 0, ∀ κ ≥ (2:ℝ), ∀ ε > 0, ε ≤ β → ∀ n : ℕ, 1 ≤ n →
    ∀ (h : Fin n → ℝ) (w : Time n → ℝ), random κ ε h w →
    κ^r*log (1/ε) ≤ B*n := by
  obtain ⟨B,hB,h⟩ := countCost counting
  have hβ := log_pos ((one_lt_div hb).mpr hb')
  let T := exp (B/(2*log (1/β)))
  have hT : 1 ≤ T := one_le_exp_iff.mpr (by positivity)
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨T*(B/log 2),by have : 0 < T := exp_pos _
                         positivity,?_⟩
  intro κ hk ε he he' n hn a w hw
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  let k := min κ ((2*n:ℝ)^p)
  have h₁ : 2 ≤ k := le_min hk (le_trans (by linarith : 2 ≤ 2*(n:ℝ))
    (Real.self_le_rpow_of_one_le (by linarith) p_gt_one.le))
  have h₂ : k ≤ κ := min_le_left _ _
  have hp : 0 < k := by linarith
  have hr : ((2*n:ℝ)^p)^r = 2*n := by rw [← rpow_mul (by positivity),pr,rpow_one]
  have h₃ : k^r ≤ 2*n := (rpow_le_rpow hp.le (min_le_right _ _) r_pos.le).trans_eq hr
  have hu := h κ hk ε he (he'.trans hb'.le) _ hn a w hw k h₁ h₂ h₃
  have hy : log (1/β) ≤ log (1/ε) :=
    log_le_log (by positivity) (one_div_le_one_div_of_le he he')
  have hx := hβ.trans_le hy
  have hd : log 2 ≤ log (κ/(k/2)) :=
    log_le_log (by norm_num) ((le_div_iff₀ (by positivity)).mpr (by linarith))
  have hv : k^r*log (1/ε) ≤ B/log 2*n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    linarith only [hu,mul_le_mul_of_nonneg_right hd (mul_pos hx (rpow_pos_of_pos hp r)).le]
  have ht : κ ≤ T*k := by
    rcases le_total κ ((2*n:ℝ)^p) with hc|hc
    · have hke : k = κ := min_eq_left hc
      rw [← hke]
      exact le_mul_of_one_le_left hp.le hT
    have hk' : k^r = 2*n := by rw [show k = _ from min_eq_right hc,hr]
    rw [hk'] at hu
    rw [← div_le_iff₀ hp,show T = _ from rfl,← log_le_log_iff (by positivity : 0 < κ/k)
      (exp_pos _),log_exp,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hn₀
    have hm := log_le_log (by positivity : 0 < κ/k)
      (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith : k/2 ≤ k))
    linarith only [hu,mul_le_mul_of_nonneg_right
      (mul_le_mul hm hy hβ.le (hl.trans_le hd).le) hn₀.le]
  have hf : κ^r ≤ T*k^r := by
    apply (rpow_le_rpow (by linarith) ht r_pos.le).trans
    rw [mul_rpow (by linarith : 0 ≤ T) hp.le]
    exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le hT r_lt_one.le).trans_eq (rpow_one _)) (by positivity)
  rw [mul_assoc T]
  exact (mul_le_mul_of_nonneg_right hf hx.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hv (by linarith))

end
end Manuscript
