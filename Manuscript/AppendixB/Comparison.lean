-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Price

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {y B M : ℝ}

lemma smallPart (hd : D.std B M) (hy : 2 ≤ y) (hh : y < log D.H)
    (hs : 2*y ≤ log D.H) :
    (X y/D.H)^(r/2) ≤ 8/log (log D.H) := by
  have hp := hd.2.1
  have hx : 0 < X y := exp_pos _
  have he : (X y/D.H)^(r/2) ≤ D.H^(-(r/4)) := by
    rw [rpow_def_of_pos (div_pos hx hp),log_div hx.ne' hp.ne',
      X,log_exp,rpow_def_of_pos hp,exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) r_pos.le]
  have h₂ : 1 < D.H := (log_pos_iff hp.le).mp (by linarith)
  have hr : 0 < r/4 := by linarith [r_pos]
  have h₁ := largeLog h₂ hr
  have ht : 1/(r/4) ≤ 8 := (div_le_iff₀ hr).mpr (by linarith [r_bounds.1])
  have hl := (errorParams hd hy hh).1
  apply he.trans
  apply h₁.trans
  exact (div_le_div_of_nonneg_right ht (log_pos h₂).le).trans
    (div_le_div_of_nonneg_left (by norm_num) hl (by linarith [log_le_sub_one_of_pos (log_pos h₂)]))

lemma ratioError (hd : D.std B M) (hy : 2 ≤ y) (hh : y < log D.H)
    (hl : 2 ≤ Λ D y) :
    (X y/D.H)^r / log (Λ D y) ≤ 16 * errorTerm D y := by
  obtain ⟨hL,hK,_,hq,hq'⟩ := errorParams hd hy hh
  obtain ⟨_,he,he',_⟩ := errorLower hd hy hh
  have hr := r_bounds.1
  have h₁ : 1/2 ≤ log (Λ D y) := by
    have ht := log_le_log (by norm_num : (0:ℝ) < 2) hl
    linarith [productLog 2 (by norm_num)]
  have hp : 0 < log (Λ D y) := by linarith
  have ht := rpow_le_rpow_of_exponent_ge hq hq'.le (by linarith : (1:ℝ)/30 ≤ r)
  have ht' := rpow_pos_of_pos hq ((1:ℝ)/30)
  have h₀ := (div_pos ht' hK).trans_le he
  rcases le_total (2*y) (log D.H) with hs|hs
  · have hs' : (X y/D.H)^(r/2) ≤ 8/log (log D.H) := smallPart hd hy hh hs
    have ha : (X y/D.H)^r ≤ (X y/D.H)^((1:ℝ)/30)*(8/log (log D.H)) := by
      conv_lhs => rw [show r=r/2+r/2 by ring,rpow_add hq]
      exact mul_le_mul (rpow_le_rpow_of_exponent_ge hq hq'.le (by linarith))
        hs' (rpow_nonneg hq.le _) ht'.le
    apply (div_le_div_of_nonneg_right ha hp.le).trans
    apply (div_le_div_of_nonneg_left (by positivity) (by norm_num : (0:ℝ)<1/2) h₁).trans
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 16))
  have hy' : 0 < y := by linarith
  rcases le_total (y^8) ((D.κ/X y)^((1:ℝ)/4)) with h|h
  · have hlog : log (log D.H) ≤ log (Λ D y) := by
      rw [Λ,min_eq_left h]
      apply log_le_log (by linarith)
      have ht₂ : y^2 ≤ y^8 := pow_le_pow_right₀ (by linarith) (by decide)
      nlinarith
    exact ((div_le_div_of_nonneg_right ht hp.le).trans
      (div_le_div_of_nonneg_left ht'.le hL hlog)).trans (by linarith)
  have hx : 0 < X y := exp_pos _
  have hk : 0 < D.κ := by linarith [hd.1]
  have hlog : log (D.κ/D.H)/4 ≤ log (Λ D y) := by
    rw [Λ,min_eq_right h,log_rpow (div_pos hk hx)]
    have hm := log_le_log (div_pos hk hd.2.1)
      (div_le_div_of_nonneg_left hk.le hx ((lt_log_iff_exp_lt hd.2.1).mp hh).le)
    linarith
  apply (div_le_div_of_nonneg_right ht hp.le).trans
  apply (div_le_div_of_nonneg_left ht'.le (by positivity) hlog).trans
  rw [div_div_eq_mul_div,mul_comm, mul_div_assoc]
  linarith

end
end Manuscript
