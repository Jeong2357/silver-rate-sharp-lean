-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.RareMax

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma lowerLog (hs : 4 ≤ s) (hb : s ≤ b) (hx : low b ≤ x) :
    0 < x ∧ s-log s < log x := by
  have hs' : 1 < s := by linarith
  have hp := zero_lt_one.trans hs'
  have hb' := hp.trans_le hb
  have hl := (sizes (hs'.le.trans hb)).2.2.1
  have hu := log_le_log hl hx
  rw [low,X,margin,log_mul (exp_pos _).ne' (rpow_pos_of_pos hb' _).ne',
    log_exp,log_rpow hb'] at hu
  have hm := log_le_sub_one_of_pos (div_pos hb' hp)
  rw [log_div hb'.ne' hp.ne'] at hm
  have hn : b/s-1 ≤ b-s := by
    rw [sub_le_iff_le_add,div_le_iff₀ hp]
    nlinarith
  exact ⟨hl.trans_le hx,by linarith [log_pos hs']⟩

lemma lowPower (D : Data) (hb : 1 ≤ b) (hx : low b ≤ x) :
    base D b ≤ x^r*b^((-5:ℝ)/6) := by
  have hp := zero_lt_one.trans_le hb
  have he := rpow_le_rpow (sizes hb).2.2.1.le hx r_pos.le
  apply le_trans _ (mul_le_mul_of_nonneg_right he (rpow_pos_of_pos hp _).le)
  rw [base,low,mul_rpow (show 0 ≤ X b from (exp_pos b).le) (show 0 ≤ margin b from (rpow_pos_of_pos hp _).le),mul_assoc,margin,← rpow_mul hp.le,
    ← rpow_add hp,div_eq_mul_inv,← rpow_neg_one]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hb (by linarith [r_bounds.2]))
    (rpow_pos_of_pos (exp_pos _) _).le

lemma centralPrice (hs : 4 ≤ s) (hb : b ∈ Set.Icc s t) (hh : t < log D.H)
    (hx : low b ≤ D.b j) (hu : ∀ y ∈ Set.Icc s t, low y ≤ D.b j → y ≤ b)
    (hn : ¬regular D j) (hj : log (D.b j) ∈ Set.Ioc s t) :
    base D b ≤ D.b j^r*(s^((-1:ℝ)/30)*deviation D j) := by
  have hp := (lowerLog hs hb.1 hx).1
  have hv : 1 < log (D.b j) := by linarith [hj.1]
  have he : log (D.b j) ≤ b := by
    apply hu _ ⟨hj.1.le,hj.2⟩
    rw [low,X,exp_log hp]
    exact mul_le_of_le_one_right hp.le
      (rpow_le_one_of_one_le_of_nonpos hv.le (by norm_num : (-1:ℝ)/5 ≤ 0))
  have hd : (log (D.b j))^((-4:ℝ)/5) < deviation D j :=
    lt_of_not_ge fun h => hn ⟨hp,hv,hj.2.trans_lt hh,h⟩
  have hw := zero_lt_one.trans hv
  apply (lowPower D (hv.le.trans he) hx).trans
  apply mul_le_mul_of_nonneg_left _ (rpow_pos_of_pos hp _).le
  apply (rpow_le_rpow_of_nonpos hw he (by norm_num : (-5:ℝ)/6 ≤ 0)).trans
  rw [show (-5:ℝ)/6 = -1/30 + -4/5 by norm_num,rpow_add hw]
  exact mul_le_mul (rpow_le_rpow_of_nonpos (by linarith : 0 < s) hj.1.le (by norm_num))
    hd.le (rpow_pos_of_pos hw _).le (rpow_pos_of_pos (by linarith : 0 < s) _).le

end Few

end
end Manuscript
