-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FewProof

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma endLength (hr : ready D s t) (hs : 8 ≤ s) (ht : star t D.H)
    (ha : t-2 ≤ a) :
    (log D.H-a)*(1/a) ≤ 140*slow s := by
  have hl : s ≤ √t := ((Real.lt_sqrt (by linarith)).mpr
    (show s^2 < t by linarith [hr.1])).le
  have he := Real.log_le_rpow_div ht.1.le (by norm_num : (0:ℝ)<1/2)
  rw [← Real.sqrt_eq_rpow] at he
  have hv : 0 < a := by nlinarith [hr.1]
  have hu : (log D.H-a)*s ≤ 140*a := by
    rw [logStar ht]
    have hk : t+32*log t-a ≤ 66*√t := by linarith
    have hp := mul_le_mul hk hl (by linarith) (show 0 ≤ 66*√t by positivity)
    nlinarith [Real.sq_sqrt ht.1.le,hr.1]
  apply le_trans _ (mul_le_mul_of_nonneg_left (reciprocal (by linarith : 1 ≤ s)) (by norm_num))
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hv (by linarith)]
  linarith

lemma onInterval (hd : D.std B M) (ha : 8 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (F D) volume a b := by
  rcases hab.eq_or_lt with rfl|h
  · simp
  exact (Upper.fInt (zero_lt_one.trans hd.1) ha h).1

lemma floorEdge (hd : D.std B M) (hr : ready D s t) (hs : 8 ≤ s)
    (hc : 0 < C) (hf : ∀ y ≥ s, y < log D.H → -C*D.mass*(1/y+errorTerm D y) ≤ F D y)
    (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ log D.H)
    (hl : (b-a)*(1/a) ≤ 140*slow s) :
    -235*C*D.mass*slow s ≤ ∫ y in a..b, F D y := by
  have hw := massPos hd
  obtain ⟨hi,he⟩ := errBound hd hr (by linarith) ha hab hb
  have hi' := onInterval hd (hs.trans ha) hab
  have hg : (∫ y in a..b, -C*D.mass*(1/a+errorTerm D y)) ≤ ∫ y in a..b, F D y := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab
      ((intervalIntegrable_const.add hi).const_mul _) hi'
    intro y hy
    apply le_trans _ (hf y (ha.trans hy.1.le) (hy.2.trans_le hb))
    exact mul_le_mul_of_nonpos_left (add_le_add (one_div_le_one_div_of_le (by linarith) hy.1.le)
      le_rfl) (by nlinarith)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hi,
    intervalIntegral.integral_const,smul_eq_mul] at hg
  linarith only [hg,mul_le_mul_of_nonneg_left (add_le_add hl he) (mul_pos hc hw).le]

lemma floorStart (hd : D.std B M) (hr : ready D s t) (hs : 8 ≤ s) (hh : s < log D.H)
    (hc : 0 < C) (hf : -C*D.mass*(1/s+errorTerm D s) ≤ F D s) :
    -5*C*D.mass*slow s ≤ F D s := by
  have h₁ : 1 ≤ s := by linarith
  have hu : (X s/D.H)^((1:ℝ)/30) ≤ 1 := rpow_le_one
    (div_pos (exp_pos _) hd.2.1).le ((div_le_one hd.2.1).mpr
      ((lt_log_iff_exp_lt hd.2.1).mp hh).le) (by norm_num)
  have he : errorTerm D s ≤ 4*slow s := by
    have hq : 3/s ≤ 3*slow s := by rw [show 3/s = 3*(1/s) by ring];linarith [reciprocal h₁]
    change s^((-6:ℝ)/5)+(X s/D.H)^((1:ℝ)/30)*remainder D ≤ _
    linarith [mul_le_mul_of_nonneg_right hu hr.2.1,hr.2.2,slower h₁ (by norm_num : (-6:ℝ)/5 ≤ -1/200)]
  linarith only [hf,mul_le_mul_of_nonneg_left (add_le_add (reciprocal h₁) he) (mul_pos hc (massPos hd)).le]

end Few

end
end Manuscript
