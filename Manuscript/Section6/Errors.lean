-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Scales

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma r_bounds : 3/5 < r ∧ r < 4/5 := by
  have hq := Sharp.pos
  have ht : rho < 5/2 := by nlinarith [rho_sq]
  have h₁ : rho^3 < (2:ℝ)^5 := by
    have hh := pow_lt_pow_left₀ ht hq.le (by norm_num : (3:ℕ) ≠ 0)
    linarith
  have h₂ : (2:ℝ)^5 < rho^4 := by
    have hh := rho_sq
    have hs := rho_gt_two
    nlinarith [show rho^4=(rho^2)^2 by ring]
  have ha := log_lt_log (pow_pos hq 3) h₁
  have hb := log_lt_log (pow_pos (by norm_num : (0:ℝ)<2) 5) h₂
  rw [log_pow,log_pow] at ha hb
  push_cast at ha hb
  rw [r,p,one_div,inv_div,lt_div_iff₀ (log_pos (by linarith [rho_gt_two])),div_lt_iff₀ (log_pos (by linarith [rho_gt_two]))]
  constructor <;> linarith

variable {D : Data} {B y M : ℝ}
def remainder (D : Data) :=
  1/log (log D.H)+1/log (D.κ/D.H)+1/sqrt (N D.h D.w D.H)

lemma errorParams (hd : D.std B M) (hy : 2 ≤ y) (hh : y < log D.H) :
    0 < log (log D.H) ∧ 0 < log (D.κ/D.H) ∧ 1 ≤ N D.h D.w D.H ∧
    0 < X y / D.H ∧ X y / D.H < 1 := by
  have hp := hd.2.1
  have hk := hd.2.2.1
  exact ⟨log_pos (by linarith),log_pos ((one_lt_div hp).mpr (by linarith)),hd.2.2.2.1,
    div_pos (exp_pos _) hp,(div_lt_one hp).mpr ((lt_log_iff_exp_lt hp).mp hh)⟩

lemma errorLower (hd : D.std B M) (hy : 2 ≤ y) (hh : y < log D.H) :
    y^((-6:ℝ)/5) ≤ errorTerm D y ∧
    (X y/D.H)^((1:ℝ)/30)/log (D.κ/D.H) ≤ errorTerm D y ∧
    (X y/D.H)^((1:ℝ)/30)/log (log D.H) ≤ errorTerm D y ∧
    (X y/D.H)^((1:ℝ)/30)/sqrt (N D.h D.w D.H) ≤ errorTerm D y := by
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := errorParams hd hy hh
  have h₅ : 0 < y := by linarith
  have h₆ := zero_lt_one.trans_le h₃
  have h₇ := rpow_pos_of_pos h₄ ((1:ℝ)/30)
  have h₈ := rpow_pos_of_pos h₅ ((-6:ℝ)/5)
  unfold errorTerm
  simp only [mul_add,mul_one_div]
  have h₉ := div_pos h₇ h₂
  have h₁₀ := div_pos h₇ h₁
  have h₁₁ := div_pos h₇ (sqrt_pos.mpr h₆)
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

lemma massRatio (D : Data) {y : ℝ} (hH : 0 < D.H) :
    D.mass*(X y)^(-r) * (X y/D.H)^r = N D.h D.w D.H := by
  have hx : 0 < X y := exp_pos _
  have h₁ := rpow_pos_of_pos hx r
  have h₂ := rpow_pos_of_pos hH r
  rw [Data.mass,W,rpow_neg hx.le,div_rpow hx.le hH.le]
  field_simp

lemma massPos (hd : D.std B M) : 0 < D.mass :=
  mul_pos (rpow_pos_of_pos hd.2.1 r) (zero_lt_one.trans_le hd.2.2.2.1)

theorem oneError : oneSmall := by
  intro B _
  refine ⟨2,by norm_num,1,le_rfl,?_⟩
  intro D hd y hy hh
  obtain ⟨_,_,hn,hq,hlt⟩ := errorParams hd hy hh
  have hx : 0 < X y := exp_pos _
  have he := (errorLower hd hy hh).2.2.2
  have hn' := zero_lt_one.trans_le hn
  have h₁ := rpow_le_rpow_of_exponent_ge hq hlt.le (by linarith [r_bounds.1] : (1:ℝ)/30 ≤ r)
  have h₂ := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right h₁ (sqrt_nonneg _)).trans he)
    (mul_pos (massPos hd) (rpow_pos_of_pos hx (-r))).le
  rw [← mul_div_assoc,massRatio D hd.2.1] at h₂
  apply le_trans _ h₂
  rw [one_le_div (sqrt_pos.mpr hn')]
  nlinarith [sq_sqrt hn'.le]

lemma largeLog {x : ℝ} (hx : 1 < x) {a : ℝ} (ha : 0 < a) :
    x^(-a) ≤ (1/a)/log x := by
  have hp := zero_lt_one.trans hx
  rw [rpow_neg hp.le,← one_div,le_div_iff₀ (log_pos hx),div_mul_eq_mul_div,one_mul,
    div_le_iff₀ (rpow_pos_of_pos hp a)]
  simpa [one_div,div_eq_mul_inv,mul_comm] using log_le_rpow_div hp.le ha

theorem lambdaError : lambdaSmall := by
  refine ⟨32,by norm_num,?_⟩
  intro B _
  refine ⟨2,by norm_num,1,le_rfl,?_⟩
  intro D hd y hy hh
  obtain ⟨_,hk,_,hq,hlt⟩ := errorParams hd hy hh
  have hH := hd.2.1
  have hx : 0 < X y := exp_pos _
  have hK : 1 < D.κ/D.H := (one_lt_div hH).mpr (by linarith [hd.2.2.1])
  have hK' := zero_lt_one.trans hK
  have hK₀ : 0 < D.κ := by linarith [hd.1]
  have hr := r_bounds.1
  have he := errorLower hd hy hh
  have hy' : 0 < y := by linarith
  have he' := (rpow_pos_of_pos hy' _).trans_le he.1
  unfold Λ
  rcases le_total (y^8) ((D.κ/X y)^((1:ℝ)/4)) with ha|ha
  · rw [min_eq_left ha,← rpow_natCast_mul hy'.le]
    have hl := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y)
      (by push_cast;linarith : (↑(8:ℕ):ℝ)*(-r/4) ≤ -6/5)
    linarith [he.1]
  rw [min_eq_right ha,← rpow_mul (div_nonneg hK₀.le hx.le),
    show (1:ℝ)/4*(-r/4)=-(r/16) by ring,
    show D.κ/X y=(D.κ/D.H)/(X y/D.H) by field_simp,div_rpow hK'.le hq.le,
    rpow_neg hq.le,div_inv_eq_mul]
  have h₁ := largeLog hK (show 0 < r/16 by linarith)
  have h₂ := rpow_le_rpow_of_exponent_ge hq hlt.le (by linarith : (1:ℝ)/30 ≤ r/16)
  have h₃ : 1/(r/16) ≤ 32 := (div_le_iff₀ (by linarith : 0 < r/16)).mpr (by linarith)
  have ht := mul_le_mul (h₁.trans (div_le_div_of_nonneg_right h₃ hk.le)) h₂
    (rpow_nonneg hq.le _) (by positivity)
  exact ht.trans (by rw [div_mul_eq_mul_div,mul_div_assoc];exact mul_le_mul_of_nonneg_left he.2.1 (by norm_num))

end
end Manuscript
