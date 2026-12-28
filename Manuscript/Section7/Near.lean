-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.RareBound

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma closeInt (D : Data) (j : ℕ) (hs : 1 ≤ s) (ht : s ≤ t) :
    IntervalIntegrable (fun y => base D y*closeStep D y j) volume s t := by
  have hm : Measurable margin := by unfold margin;fun_prop
  have h : MeasurableSet {y | 0 < D.b j ∧ |y-log (D.b j)| ≤ margin y} :=
    (fixed _).inter (measurableSet_le (show Measurable (fun y : ℝ => |y-log (D.b j)|) by fun_prop) hm)
  exact (eventInt _ h s t).continuousOn_mul (baseCont D hs ht)

lemma closeWidth (hy : 4 ≤ y) (hx : |y-x| ≤ margin y) :
    |y-x| < 1 ∧ 1 ≤ x ∧ |y-x| ≤ 2*margin x := by
  have hp : 1 < y := by linarith
  have hu := zero_lt_one.trans hp
  have hv : |y-x| < 1 := hx.trans_lt (rpow_lt_one_of_one_lt_of_neg hp (by norm_num : (-1:ℝ)/5 < 0))
  obtain ⟨hl,hr⟩ := abs_lt.mp hv
  have h₁ : 1 ≤ x := by linarith
  refine ⟨hv,h₁,hx.trans ?_⟩
  have he := rpow_le_rpow_of_nonpos (zero_lt_one.trans_le h₁)
    (show x ≤ 2*y by linarith) (by norm_num : (-1:ℝ)/5 ≤ 0)
  rw [mul_rpow (by norm_num) hu.le] at he
  have hh : (1:ℝ)/2 ≤ (2:ℝ)^((-1:ℝ)/5) := by
    rw [one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  unfold margin
  linarith [mul_le_mul_of_nonneg_right hh (rpow_pos_of_pos hu ((-1:ℝ)/5)).le]

lemma closeBase (hy : 4 ≤ y) (hx : 0 < D.b j) (he : |y-log (D.b j)| ≤ margin y) :
    base D y ≤ 2*exp 1*D.b j^r/log (D.b j) := by
  obtain ⟨ha,hb,_⟩ := closeWidth hy he
  have hp := zero_lt_one.trans_le hb
  obtain ⟨hl,hr⟩ := abs_lt.mp ha
  have hh : (X y)^r ≤ exp 1*D.b j^r := by
    rw [X,← exp_mul,rpow_def_of_pos hx,← exp_add,exp_le_exp]
    nlinarith [r_pos,r_lt_one]
  rw [base,div_le_div_iff₀ (by linarith) hp]
  linarith only [mul_le_mul_of_nonneg_right hh hp.le,
    mul_le_mul_of_nonneg_left (show log (D.b j) ≤ 2*y by linarith)
      (mul_pos (exp_pos 1) (rpow_pos_of_pos hx r)).le]

lemma area (ht : s ≤ t) (hc : 0 ≤ C) (hh : 0 ≤ a) :
    (∫ y in s..t, (Set.Icc (x-a) (x+a)).indicator (fun _ => C) y) ≤ 2*a*C := by
  rw [intervalIntegral.integral_of_le ht,setIntegral_indicator measurableSet_Icc,
    setIntegral_const,smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hc
  apply (measureReal_mono Set.inter_subset_right (measure_Icc_lt_top (μ:=volume)).ne).trans
  rw [volume_real_Icc, max_eq_left (by linarith)]
  linarith

end Few

end
end Manuscript
