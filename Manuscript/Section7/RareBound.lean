-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.IntegratePrice

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma slower (hs : 1 ≤ s) (ha : a ≤ -1/200) : s^a ≤ slow s :=
  rpow_le_rpow_of_exponent_le hs ha

lemma lowTail (hd : D.std B M) (hc : 0 < C)
    (h : ∀ y ≤ log D.H, weight D y (y+1) (fun _ => 1) ≤ C*D.mass)
    (hs : 1 ≤ s) (hh : s ≤ log D.H) :
    s^((-5:ℝ)/6)*weight D (s-log s) s (fun _ => 1) ≤ 3*C*slow s*D.mass := by
  obtain ⟨z,hz,hu⟩ := Upper.unitSum hd hc h (sub_le_self s (log_nonneg hs)) hh
    (fun _ => zero_le_one) id (fun y _ => by simp)
  have hp := zero_lt_one.trans_le hs
  have hl : log s ≤ 2*s^((1:ℝ)/2) := by linarith [log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/2)]
  have he : z-(s-log s) ≤ 3*s^((1:ℝ)/2) := by
    linarith [hz.2,one_le_rpow hs (by norm_num : (0:ℝ) ≤ 1/2)]
  have hw := massPos hd
  have hq := hu.trans (mul_le_mul_of_nonneg_right he (mul_pos hc hw).le)
  apply le_trans (mul_le_mul_of_nonneg_left hq (rpow_pos_of_pos hp _).le)
  have hf : s^((-5:ℝ)/6)*s^((1:ℝ)/2) ≤ slow s := by
    rw [← rpow_add hp]
    exact slower hs (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left hf (mul_pos hc hw).le]

lemma topTail (hd : D.std B M) (hs : 1 ≤ s) (ht : s ≤ t) (hh : t < log D.H) :
    base D t*N D.h D.w (X t) ≤ slow s*D.mass := by
  have hx : 0 < X t := exp_pos _
  have hn := hd.2.2.2.2.2.2.2.1 _ hx ((lt_log_iff_exp_lt hd.2.1).mp hh).le
  apply (mul_le_mul_of_nonneg_left hn (basePos D (hs.trans ht)).le).trans
  have hp := zero_lt_one.trans_le hs
  have hq : 1/t ≤ slow s := by
    apply (one_div_le_one_div_of_le hp ht).trans
    rw [one_div,← rpow_neg_one]
    exact slower hs (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hq (massPos hd).le)
  rw [base,rpow_neg hx.le]
  have := rpow_pos_of_pos hx r
  have := hp.trans_le ht
  field_simp
  <;> exact le_rfl

lemma rareBound (hd : D.std B M) (hc : 0 < C)
    (h : ∀ y ≤ log D.H, weight D y (y+1) (fun _ => 1) ≤ C*D.mass)
    (hs : 4 ≤ s) (ht : s ≤ t) (hh : t < log D.H) :
    (∫ y in s..t, base D y*truncated D (rareStep D y)) ≤
      (12*C+4)*slow s*total D s t := by
  have h₁ : 1 ≤ s := by linarith
  have hv := weightPos hd s t (deviation D) (fun v => (devBounds D v).1)
  have hp : 0 < slow s := rpow_pos_of_pos (zero_lt_one.trans_le h₁) _
  apply (rareSum hd hs ht hh).trans
  unfold total
  linarith only [lowTail hd hc h h₁ (ht.trans hh.le),topTail hd h₁ ht hh,
    mul_le_mul_of_nonneg_right (slower h₁ (by norm_num : (-1:ℝ)/30 ≤ -1/200)) hv,
    mul_nonneg (mul_pos hc hp).le hv]

end Few

end
end Manuscript
