-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.BestRatio

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma invertRate {d x κ : ℝ} (hd : 0 < d) (hx : 0 < x) (hk : 0 ≤ κ)
    (h : d*κ^r ≤ x) : κ ≤ x^p/d^p := by
  have hh := rpow_le_rpow (rpow_nonneg hk r) ((le_div_iff₀ hd).mpr (by rwa [mul_comm])) p_pos.le
    (y:=x/d)
  rw [← rpow_mul hk,mul_comm r,pr,rpow_one,div_rpow hx.le hd.le] at hh
  exact hh

lemma convexSmall {c : ℝ} (hc : 0 < c) (hr : rate 2 c true)
    {n : ℕ} (hn : 1 ≤ n) (h : Fin n → ℝ) {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1/4)
    (hh : R 1 h true ≤ ENNReal.ofReal t) :
    (c*log 2)^p/2*(n:ℝ)^(-p) ≤ t := by
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  have hd := mul_pos hc (log_pos (by norm_num : (1:ℝ) < 2))
  have hv (κ : ℝ) (hk : 2 ≤ κ) (hkt : κ*t ≤ 1/2) : κ ≤ (n:ℝ)^p/(c*log 2)^p :=
    invertRate hd hn₀ (by linarith) (convexLowerStep hr hn hk ht hkt hh)
  have hp := rpow_pos_of_pos hd p
  have hx := rpow_pos_of_pos hn₀ p
  have ht₀ : 0 < t := by
    apply ht.lt_of_ne
    intro hz
    have hb := hv (2+(n:ℝ)^p/(c*log 2)^p) (by linarith [div_pos hx hp]) (by rw [← hz];norm_num)
    linarith
  have hb := hv (1/(2*t)) ((le_div_iff₀ (by positivity)).mpr (by linarith))
    (by apply le_of_eq;field_simp)
  rw [div_le_div_iff₀ (by positivity) hp] at hb
  rw [rpow_neg hn₀.le,← div_eq_mul_inv,div_le_iff₀ hx]
  linarith

theorem convexOfStrong : StrongLowerBound → ConvexLowerBound := by
  intro strongRate
  obtain ⟨c,hc,hr⟩ := strongRate 2 (by norm_num)
  have hd := mul_pos hc (log_pos (by norm_num : (1:ℝ) < 2))
  refine ⟨min (1/4) ((c*log 2)^p/2),by positivity,?_⟩
  intro L hL n hn h
  apply le_trans _ (RScale hL h true)
  let R₀ := R 1 (scaled h L) true
  by_cases ht : R₀ = ⊤
  · exact le_top.trans_eq ht.symm
  apply (ENNReal.ofReal_le_iff_le_toReal ht).mpr
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  rcases lt_or_ge R₀.toReal (1/4) with h₁|h₁
  · apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
    exact convexSmall hc hr hn _ ENNReal.toReal_nonneg h₁ (ENNReal.ofReal_toReal ht).symm.le
  apply le_trans _ h₁
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
    (mul_le_of_le_one_right (by norm_num) (rpow_le_one_of_one_le_of_nonpos hx (neg_nonpos.mpr p_pos.le)))

end
end Manuscript
