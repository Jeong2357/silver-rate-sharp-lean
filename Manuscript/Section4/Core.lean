-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Definitions

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

theorem updateEq : gdStep := by
  intro d n h g x i
  unfold iterate
  rw [List.take_succ_eq_append_getElem (by simp), List.foldl_append]
  simp

lemma rho_gt_two : 2 < rho := by
  have h := Real.sqrt_nonneg 2
  unfold rho
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma rho_sq : rho^2 = 2*rho+1 := by
  unfold rho
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma p_gt_one : 1 < p := by
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  unfold p
  exact (one_lt_div hp).mpr (log_lt_log (by norm_num) rho_gt_two)

lemma p_pos : 0 < p := by linarith [p_gt_one]
lemma r_pos : 0 < r := one_div_pos.mpr p_pos
lemma r_lt_one : r < 1 := (div_lt_one p_pos).mpr p_gt_one
lemma pr : p*r = 1 := by rw [r, mul_one_div, div_self p_pos.ne']
lemma gamma_gt : p < gamma := by
  have hp : 0 < 2 - sqrt 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  apply (lt_div_iff₀ hp).mpr
  exact mul_lt_of_lt_one_right p_pos (by linarith [show 2 < 1+sqrt 2 from rho_gt_two])
lemma gamma_pos : 0 < gamma := p_pos.trans gamma_gt

lemma gamma_r : gamma*r = (rho+1)/2 := by
  unfold gamma
  rw [div_mul_eq_mul_div, pr]
  have hp : 0 < 2 - sqrt 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [div_eq_div_iff hp.ne' (by norm_num : (2:ℝ) ≠ 0)]
  unfold rho
  nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

lemma rho_r : rho^r = 2 := by
  have h := log_pos (by linarith [rho_gt_two] : 1 < rho)
  rw [rpow_def_of_pos (by linarith [rho_gt_two] : 0 < rho), r,p,one_div,inv_div,
    mul_div_cancel₀ _ h.ne',exp_log (by norm_num : (0:ℝ)<2)]

theorem productLog : productInequality := by
  intro b hb
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hb)) hb.le
  rw [log_inv,mul_sub,mul_inv_cancel₀ hb.ne'] at h
  linarith

theorem logReplacement : threeMass := by
  intro κ k H hH hk hκ a b ha hb
  apply hb.trans
  exact div_le_div_of_nonneg_left ha (log_pos ((one_lt_div hH).mpr hk))
    (log_le_log (div_pos (hH.trans hk) hH) (by gcongr))

set_option maxHeartbeats 1500000 in
theorem idealProducts : tableIdeal := by
  intro i
  fin_cases i <;> simp only [weighted,Fin.sum_univ_succ, Pi.mul_apply]
  · change (1:ℝ)/|1| * (1) * 1 + ((2:ℝ)/|1| * (1) * 1 + ((1:ℝ)/|1| * (1) * 1 + ((1:ℝ)/|1| * (1) * 1 + ((1:ℝ)/|1| * (1) * 1 + (0))))) = 6
    norm_num [rho] <;> ring
  · change (1:ℝ)/|1| * (1) * 1 + ((2:ℝ)/|1| * (1) * 1 + ((1:ℝ)/|1| * (1) * 1 + ((1:ℝ)/|1| * (-rho) * 1 + ((1:ℝ)/|1| * (-rho) * 1 + (0))))) = 2-2*sqrt 2
    norm_num [rho] <;> ring
  · change (1:ℝ)/|1| * (1) * 1 + ((2:ℝ)/|1| * (-rho) * 1 + ((1:ℝ)/|1| * (-rho) * 1 + ((1:ℝ)/|1| * (rho) * 1 + ((1:ℝ)/|1| * (rho) * 1 + (0))))) = -sqrt 2
    norm_num [rho] <;> ring
  · change (1:ℝ)/|1| * (1) * 1 + ((2:ℝ)/|1| * (-rho) * 1 + ((1:ℝ)/|1| * (rho^2) * 1 + ((1:ℝ)/|1| * (rho) * 1 + ((1:ℝ)/|1| * (-rho^2) * 1 + (0))))) = -sqrt 2
    norm_num [rho] <;> ring
  · change (1:ℝ)/|1| * (1*1) * 1 + ((2:ℝ)/|1| * (1*1) * 1 + ((1:ℝ)/|1| * (1*1) * 1 + ((1:ℝ)/|1| * (0* (-rho)) * 1 + ((1:ℝ)/|1| * (0* (-rho)) * 1 + (0))))) = 4
    norm_num [rho] <;> ring
  · change (1:ℝ)/|1| * (1*1) * 1 + ((2:ℝ)/|1| * (0*(-rho)) * 1 + ((1:ℝ)/|1| * (0*(-rho)) * 1 + ((1:ℝ)/|1| * (0*rho) * 1 + ((1:ℝ)/|1| * (0*rho) * 1 + (0))))) = 1
    norm_num [rho] <;> ring
  · change (1:ℝ)/|1| * (1*1) * 1 + ((2:ℝ)/|1| * (1*(-rho)) * 1 + ((1:ℝ)/|1| * (0*rho^2) * 1 + ((1:ℝ)/|1| * (1*rho) * 1 + ((1:ℝ)/|1| * (0*(-rho^2)) * 1 + (0))))) = -sqrt 2
    norm_num [rho] <;> ring

end
end Manuscript
