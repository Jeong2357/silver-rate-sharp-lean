-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Record

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma recordFloor (counting : CountBound) (last : LastIterateBounds) :
    ∃ c > 0, ∀ n : ℕ, ∀ h : Fin (n+1) → ℝ,
    2 ≤ h (Fin.last n) → (∀ i, h i ≤ h (Fin.last n)) →
    ENNReal.ofReal (c*((n+1:ℕ):ℝ)^(-qAny)) ≤ R 1 h false := by
  obtain ⟨B,hB,hb⟩ := recordCost counting last
  have hq := zero_lt_one.trans qAnySpec.1
  refine ⟨min (1/16) (B^(-qAny)),by positivity,?_⟩
  intro n h hm hh
  have hn : 1 ≤ ((n+1:ℕ):ℝ) := by simp
  have hn₀ := zero_lt_one.trans_le hn
  rcases le_total (R 1 h false) (1/16) with hr|hr
  · obtain ⟨hf,hp,_⟩ := sizeFloor (Nat.succ_pos _) hr
    rw [ENNReal.ofReal_le_iff_le_toReal hf]
    have he := rpow_le_rpow
      (by positivity) (hb n h hm hh hr) hq.le
    rw [← rpow_mul (by positivity),qAnySpec.2,rpow_one,mul_rpow hB.le hn₀.le] at he
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
    rw [rpow_neg hB.le,rpow_neg hn₀.le,← mul_inv,← one_div,div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hp] at he
    rwa [mul_comm]
  apply le_trans _ hr
  rw [show (1/16 : ENNReal) = ENNReal.ofReal (1/16) by rw [ENNReal.ofReal_div_of_pos (by norm_num)];norm_num]
  apply ENNReal.ofReal_le_ofReal
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
    (mul_le_of_le_one_right (by norm_num) (rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hq.le)))

lemma boundedFloor {b c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ n > k, ∀ h : Fin n → ℝ, (∀ i, h i ≤ b) →
    ENNReal.ofReal (c*(n:ℝ)^(-qAny)) ≤ R 1 h false := by
  have hq := sub_pos.mpr qAnySpec.1
  let D := c*8*(1+|b|)
  have hD : 0 < D := by unfold D;positivity
  obtain ⟨k,hk⟩ := exists_nat_gt (D^((qAny-1)⁻¹))
  refine ⟨k,?_⟩
  intro n hn h hh
  have hn' : 1 ≤ n := by omega
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hn₀ := zero_lt_one.trans_le hn₁
  have hu := rpow_le_rpow (by positivity) (hk.le.trans (Nat.cast_le.mpr hn.le)) hq.le
  rw [← rpow_mul hD.le,inv_mul_cancel₀ hq.ne',rpow_one,rpow_sub hn₀,rpow_one,
    le_div_iff₀ hn₀] at hu
  have hs : S h ≤ n*|b| := by
    apply (sum_le_card_nsmul univ _ |b| (fun i _ => max_le
      ((hh i).trans (le_abs_self _)) (abs_nonneg _))).trans
    simp
  apply le_trans _ (sumFloor n hn' h)
  apply ENNReal.ofReal_le_ofReal
  have hp := sumPositive h
  rw [rpow_neg hn₀.le,← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
  unfold D at hu
  linarith [mul_le_mul_of_nonneg_left hs hc.le,mul_le_mul_of_nonneg_left hn₁ hc.le]

end
end Manuscript
