-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Gain
import Manuscript.AppendixC.FiveBlock
import Manuscript.Section7.Subcuts

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

lemma kY (hj : good D y j) (hy : 1 ≤ y) (hl : Λ D y = y^8)
    (hk : prev (cuts D y) j ≠ 0) : D.b (prev (cuts D y) j) ≤ Y D y := by
  apply (hj.2.1.1.2.1 hk).trans
  rw [Y,hl,mul_comm (X y),δ,← rpow_mul (by linarith : 0 ≤ y),← rpow_natCast]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hy (by norm_num)) (exp_pos y).le

lemma gainRatio {a : Five} (hd : D.std B M) (ht : star t D.H) (hy : y ≤ t)
    (hf : fine D y A a) :
    sumPos D a.u.k a.u.j * ‖(a.block D y).x a.u.j‖ ≤
      4*D.b a.u.j * ‖(a.block D y).x a.u.k‖ := by
  have hs := posS hf
  obtain ⟨hu,_,hu'⟩ := endPos hd ht hy hf
  have hj := hu.trans_le hu'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,normEndEq,mul_pow]
  let S := sumPos D a.u.k a.u.j
  have he : S*norm4 a D y ≤ 7 := by linarith [(lastNorm hf).2]
  have hz : 0 ≤ norm4 a D y := nonneg_of_mul_nonneg_right
    ((by norm_num : (0:ℝ) ≤ 5999/1000).trans (lastNorm hf).1) hs
  have h₀ := pow_le_pow_left₀ hu.le hu' 2
  linarith only [mul_le_mul_of_nonneg_left h₀ (mul_nonneg (sq_nonneg S) hz),
    mul_le_mul_of_nonneg_left he (mul_nonneg hs.le (sq_nonneg (D.b a.u.j))),
    mul_le_mul_of_nonneg_left (normStart hf) (sq_nonneg (D.b a.u.j)),
    mul_nonneg hs.le (sq_nonneg (D.b a.u.j))]

lemma upperGain {a : Five} (hd : D.std B M) (ht : star t D.H) (hy : y ≤ t)
    (hf : fine D y A a) (hc : 0 < C₁) (hq : 0 < c₁) (ho : (a.block D y).ok D a.u.k a.u.j) :
    (a.block D y).gain a.u.k a.u.j ≤ tau D y C₁ c₁ a.u.k a.u.j + (8+C₁) := by
  have h₁ : 1 ≤ y := le_trans (by norm_num) hf.1.2.2.1
  have hp := zero_lt_one.trans_le h₁
  have hm := termLe (D:=D) (k:=a.u.k) (j:=a.u.j) hp hc hq
  have hs := posS hf
  have hk := norm_pos_iff.mpr ho.2.2.1
  have hj := norm_pos_iff.mpr ho.2.2.2.1
  have hu := (endPos hd ht hy hf)
  have hb := hu.1.trans_le hu.2.2
  have hz := zero_lt_one.trans_le hf.1.2.2.2.2.1
  have hw : P D y/6 ≤ sumPos D a.u.k a.u.j := by
    have hδ := (Geometry.small hf.1.2.2.1)
    have he : δ y ≤ 1/1000 := by grind
    linarith [mul_le_mul_of_nonneg_right he (show 0 ≤ X y from (exp_pos _).le),
      hf.1.2.2.2.2.2.1,(sizeS hf).1,hs]
  have hd' : 0 < sumPos D a.u.k a.u.j+P D y/6 := by positivity
  have hn : ‖(a.block D y).x a.u.j‖/‖(a.block D y).x a.u.k‖ ≤
      8*(D.b a.u.j/(sumPos D a.u.k a.u.j+P D y/6)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ hk hd']
    linarith only [gainRatio hd ht hy hf,mul_le_mul_of_nonneg_left hw hj.le]
  have hr := log_le_log (div_pos hj hk) hn
  rw [log_mul (by norm_num) (div_pos hb hd').ne'] at hr
  unfold term at hm
  unfold Block.gain
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8),div_le_self hc.le h₁]

end Level

end
end Manuscript
