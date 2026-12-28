-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Joined

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Join
variable {D : Data} {k j i : ℕ} {y ζ s t : ℝ}

lemma expense {W κ h : ℝ} (hw : 0 < W) (hk : 2*W ≤ κ) (hh : |h| ≤ W) :
    loss h (1/κ) ≤ |h|/W := by
  have hk' : 0 < κ := by linarith
  have hs : 0 < 1-h/κ := sub_pos.mpr ((div_lt_one hk').mpr (by linarith [le_abs_self h]))
  unfold loss
  rw [show 1/κ*h = h/κ by ring,abs_of_pos hs]
  apply max_le (by positivity)
  rw [← log_inv]
  apply (log_le_sub_one_of_pos (inv_pos.mpr hs)).trans
  rw [sub_le_iff_le_add,inv_le_iff_one_le_mul₀ hs]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self h) hw.le,
    mul_le_mul_of_nonneg_right (le_abs_self h) (abs_nonneg h),
    mul_le_mul_of_nonneg_right hk (abs_nonneg h),
    mul_le_mul_of_nonneg_left hh (abs_nonneg h)]

lemma shortMu (hw : 0 < Y D y) (hk : 2*Y D y ≤ D.κ) {J : Finset ℕ}
    (hs : ¬long D y J) : mu D y J ≤ 2 := by
  calc
    _ ≤ ∑ i ∈ J, (2*|D.b i|)/Y D y := by
      apply sum_le_sum
      intro i hi
      rw [mul_div_assoc]
      linarith [expense hw hk (shortBound hs hi),
        log_le_sub_one_of_pos (show 0 < 1+|D.b i|/Y D y by positivity)]
    _ ≤ 2 := by
      rw [← sum_div,← mul_sum,div_le_iff₀ hw]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt hs) (by norm_num)

lemma lambdaBig {B M : ℝ} (hd : D.std B M) (hy : 32 ≤ y) (hh : y < log D.H)
    (hm : 1000^4 ≤ M) : 1000 ≤ Λ D y := by
  have hx : 0 < X y := exp_pos _
  have hk : 0 < D.κ := by linarith [hd.1]
  apply le_min
  · exact (by norm_num : (1000:ℝ) ≤ 32^8).trans (pow_le_pow_left₀ (by norm_num) hy 8)
  have he := (hm.trans hd.2.2.2.2.1.2.1).trans
    (div_le_div_of_nonneg_left hk.le hx ((lt_log_iff_exp_lt hd.2.1).mp hh).le)
  by_contra! hn
  have hu := pow_lt_pow_left₀ hn (rpow_nonneg (div_nonneg hk.le hx.le) _) (by decide : (4:ℕ) ≠ 0)
  rw [fourth (div_nonneg hk.le hx.le)] at hu
  exact hu.not_ge he

lemma scaleStep (hy : 0 < Λ D y) (hj : X y/rho^2 < D.b j) :
    Y D y ≤ 6*Λ D y*D.b j := by
  have hr : 0 < rho := by linarith [rho_gt_two]
  have h : rho^2 ≤ 6 := by nlinarith [rho_sq]
  have hx : 0 < X y := exp_pos _
  have hp := (div_pos hx (pow_pos hr 2)).trans hj
  rw [div_lt_iff₀ (by positivity)] at hj
  unfold Y
  linarith only [mul_le_mul_of_nonneg_right
    (hj.le.trans (mul_le_mul_of_nonneg_left h hp.le)) hy.le]

end Join

end
end Manuscript
