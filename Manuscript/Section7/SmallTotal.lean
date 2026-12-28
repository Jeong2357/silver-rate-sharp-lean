-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.NearBound

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

def ready (D : Data) (s t : ℝ) :=
  s^2+4 < t ∧ 0 ≤ remainder D ∧ remainder D ≤ 3/s

lemma setup (B : ℝ) (hs : 1 ≤ s) : ∃ M ≥ (1:ℝ), ∀ D : Data, D.std B M →
    ∀ t, star t D.H → ready D s t := by
  let a := s^2+4
  have hp := zero_lt_one.trans_le hs
  have ha : 0 < a := by unfold a;positivity
  refine ⟨max 1 (max (exp a*a^32+1) (max (exp (exp s)) (max (exp s) (s^2)))),le_max_left ..,?_⟩
  intro D hd t ht
  refine ⟨starLarge ht ha (lt_of_lt_of_le (b:=exp a*a^32+1) (by linarith)
    (le_trans (by simp) hd.2.2.2.2.1.1)),remainderSmall hd hp (by simp) (by simp) (by simp)⟩

lemma slowPos (hs : 1 ≤ s) : 0 < slow s :=
  rpow_pos_of_pos (zero_lt_one.trans_le hs) _
lemma reciprocal (hs : 1 ≤ s) : 1/s ≤ slow s := by
  rw [one_div,← rpow_neg_one]
  exact slower hs (by norm_num)
lemma errPos (hr : ready D s t) (hh : 0 < D.H) (hy : 1 ≤ y) :
    0 ≤ errorTerm D y := by
  have hp := zero_lt_one.trans_le hy
  exact add_nonneg (rpow_pos_of_pos hp _).le
    (mul_nonneg (rpow_pos_of_pos (div_pos (exp_pos y) hh) _).le hr.2.1)
lemma errBound (hd : D.std B M) (hr : ready D s t) (hs : 1 ≤ s)
    (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ log D.H) :
    IntervalIntegrable (errorTerm D) volume a b ∧
    (∫ y in a..b, errorTerm D y) ≤ 95*slow s := by
  have hh := ha.trans (hab.trans hb)
  obtain ⟨h,h₁⟩ := errorIntegral hs hh hd.2.1 hr.2.1
  refine ⟨h.mono_set (by rw [Set.uIcc_of_le hab,Set.uIcc_of_le hh];exact Set.Icc_subset_Icc ha hb),?_⟩
  apply (intervalIntegral.integral_mono_interval ha hab hb ?_ h).trans
  · have hr₀ : 3/s ≤ 3*slow s := by rw [show 3/s = 3*(1/s) by ring];linarith [reciprocal hs]
    linarith [hr.2.2,reciprocal hs,slower hs (by norm_num : (-1:ℝ)/5 ≤ -1/200)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact errPos hr hd.2.1 (hs.trans hy.1.le)

lemma slowInt (hs : 1 ≤ s) (ht : s ≤ t) :
    IntervalIntegrable (fun y : ℝ => y^((-201:ℝ)/200)) volume s t ∧
    (∫ y in s..t, y^((-201:ℝ)/200)) ≤ 200*slow s := by
  have hh : (0:ℝ) ∉ Set.uIcc s t := by
    rw [Set.uIcc_of_le ht]
    exact fun h => (zero_lt_one.trans_le hs).not_ge h.1
  have hp := (zero_lt_one.trans_le hs).trans_le ht
  refine ⟨intervalIntegral.intervalIntegrable_rpow (Or.inr hh),?_⟩
  rw [integral_rpow (Or.inr ⟨by norm_num,hh⟩),show (-201:ℝ)/200+1=(-1:ℝ)/200 by norm_num,slow]
  linarith [rpow_pos_of_pos hp ((-1:ℝ)/200)]

end Few

end
end Manuscript
