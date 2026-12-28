-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.NearDrop
import Manuscript.Section7.NearWindow

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma marginShift (hs : 4 ≤ s) : (s-1)^((-1:ℝ)/5) ≤ 2*slow s := by
  have hp : 0 < s-1 := by linarith
  have he := rpow_le_rpow_of_nonpos (by linarith : 0 < s) (show s ≤ 2*(s-1) by linarith)
    (by norm_num : (-1:ℝ)/5 ≤ 0)
  rw [mul_rpow (by norm_num) hp.le] at he
  have hh : (1:ℝ)/2 ≤ (2:ℝ)^((-1:ℝ)/5) := by
    rw [one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  linarith [mul_le_mul_of_nonneg_right hh (rpow_pos_of_pos hp ((-1:ℝ)/5)).le,
    slower (by linarith : 1 ≤ s) (by norm_num : (-1:ℝ)/5 ≤ -1/200)]

lemma nearBound (hd : D.std B M) (hc : 0 < C)
    (h : ∀ y ≤ log D.H, weight D y (y+1) (fun _ => 1) ≤ C*D.mass)
    (hs : 4 ≤ s) (ht : s ≤ t) (hh : t+1 ≤ log D.H) :
    (∫ y in s..t, base D y*truncated D (closeStep D y)) ≤
      160*exp 1*C*slow s*D.mass := by
  rw [(exchange D (closeStep D) (fun j => closeInt D j (by linarith) ht)).2]
  have hv := avgMono (f:=fun i => ∑ j ∈ Icc 1 i, ∫ y in s..t, base D y*closeStep D y j)
    hd.2.2.2.2.2.1.1 (fun i _ => sum_le_sum (fun j _ => nearCase D hs ht j))
  simp only [← mul_sum,avgMul] at hv
  have hu : truncated D (fun j => ∫ y in s..t, base D y*closeStep D y j) ≤
      8*exp 1 * truncated D (marked D (s-1) (t+1) (nearWeight D)) := hv
  rw [truncatedMarked] at hu
  have hm := nearSum hd hc h (by linarith : 1 ≤ s-1) (by linarith) hh
  have hw := massPos hd
  apply hu.trans
  apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 8*exp 1)).trans
  linarith only [mul_le_mul_of_nonneg_left (marginShift hs)
    (show 0 ≤ exp 1*C*D.mass by positivity)]

lemma logStar (ht : star t D.H) : log D.H = t+32*log t := by
  rw [← ht.2,log_mul (exp_pos t).ne' (pow_pos ht.1 _).ne',log_exp,log_pow];norm_num

lemma room (ht : star t D.H) (hy : 4 ≤ t) : t+1 ≤ log D.H := by
  have hh : 1 ≤ log t := (le_log_iff_exp_le ht.1).mpr (by linarith [Real.exp_one_lt_d9])
  rw [logStar ht]
  linarith

end Few

end
end Manuscript
