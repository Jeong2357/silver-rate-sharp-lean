-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Remaining

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Geometry
variable {D : Data} {y a b x m : ℝ} {v : ℕ}
def err (y : ℝ) := 2*(margin y)^2

lemma small (hy : (1000:ℝ)^50 ≤ y) :
    1 ≤ y ∧ 0 < margin y ∧ margin y ≤ 1/1000 ∧ δ y ≤ 1/1000 := by
  have h : 1 ≤ y := le_trans (by norm_num) hy
  have hp := zero_lt_one.trans_le h
  have hδ : δ y ≤ 1/1000 := by
    unfold δ
    rw [show (-1:ℝ)/50= -(1/50) by ring,rpow_neg hp.le,← one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000)
    have hh := rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1000^50) hy (by norm_num : (0:ℝ) ≤ 1/50)
    rw [← rpow_natCast_mul (by norm_num : (0:ℝ)≤1000)] at hh
    norm_num at hh
    exact hh
  exact ⟨h,rpow_pos_of_pos hp _,(rpow_le_rpow_of_exponent_le h
    (by norm_num : (-1:ℝ)/5 ≤ -1/50)).trans hδ,hδ⟩

lemma errEq (hy : 1 ≤ y) : err y = 2*y^((-2:ℝ)/5) := by
  unfold err margin
  rw [← rpow_mul_natCast (by linarith : 0 ≤ y)]
  norm_num

lemma logLower (hy : 1 ≤ y) (ha : X y * margin y < a) :
    y/2 ≤ log a := by
  have hp := zero_lt_one.trans_le hy
  have hm : 0 < margin y := rpow_pos_of_pos hp _
  have ht := log_lt_log (mul_pos (exp_pos _) hm) ha
  rw [log_mul (exp_pos _).ne' hm.ne',log_exp,margin,log_rpow hp] at ht
  linarith [log_le_sub_one_of_pos hp]

lemma errorAt (hy : 1 ≤ y) (ha : X y * margin y < a) :
    (log a)^((-2:ℝ)/5) ≤ err y := by
  have hp := zero_lt_one.trans_le hy
  rw [errEq hy]
  have h := logLower hy ha
  apply (rpow_le_rpow_of_nonpos (by linarith : (0:ℝ)<y/2) h (by norm_num : (-2:ℝ)/5 ≤ 0)).trans
  rw [div_rpow hp.le (by norm_num : (0:ℝ) ≤ 2),div_eq_mul_inv,
    ← rpow_neg (by norm_num : (0:ℝ) ≤ 2), mul_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg hp.le _)
  simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (by norm_num : -((-2:ℝ)/5) ≤ 1)

def close (e a b : ℝ) := |a-b| ≤ e*b
def balanced (D : Data) (y : ℝ) (v : ℕ) :=
  |sumPos D (before D v) v-rho*D.b v| ≤ err y * D.b v ∧
  |sumPos D v (afterCut D v)-rho*D.b v| ≤ err y * D.b v ∧
  |sumPos D (before D v) (afterCut D v)-rho^2*D.b v| ≤ 2*err y * D.b v

lemma balance (hy : 1 ≤ y) (hv : v ∈ Icc 1 D.n) (ha : X y*margin y < D.b v)
    (hr : regular D v) : balanced D y v := by
  obtain ⟨_,hl,hu,hm⟩ := regularIntervals D v hv hr
  have h := errorAt hy ha
  have ht := mul_le_mul_of_nonneg_right h hr.1.le
  exact ⟨hl.trans ht,hu.trans ht,hm.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) hr.1.le)⟩

lemma sepUpper (ha : 0 < a) (hax : a ≤ X y) (hg : margin y < |y-log a|) :
    (1+margin y)*a < X y := by
  have h := (log_le_iff_le_exp ha).mpr hax
  rw [abs_of_nonneg (sub_nonneg.mpr h)] at hg
  have he := exp_lt_exp.mpr (by linarith : margin y + log a < y)
  rw [exp_add,exp_log ha] at he
  apply lt_of_le_of_lt _ he
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (margin y)]) ha.le

lemma sepLower (hax : X y < a) (hg : margin y < |y-log a|) :
    (1+margin y)*X y < a := by
  have ha := (exp_pos y).trans hax
  have h := (lt_log_iff_exp_lt ha).mpr hax
  rw [abs_of_nonpos (sub_nonpos.mpr h.le)] at hg
  have he := exp_lt_exp.mpr (by linarith : margin y + y < log a)
  rw [exp_add,exp_log ha] at he
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (margin y)])
    (exp_pos _).le) he
end Geometry

end
end Manuscript
