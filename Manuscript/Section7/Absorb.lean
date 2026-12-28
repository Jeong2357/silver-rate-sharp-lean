-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Large
import Manuscript.Section7.Combine

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

lemma absorb {R : ℝ} (hr : 0 < R) (hc : 0 < C₁) (hq : 0 < c₁) :
    ∃ s ≥ (1:ℝ), ∀ y ≥ s, C₁/y*R ≤ c₁*margin y/6 := by
  obtain ⟨s,hs,h⟩ := smallExponent (show 0 < c₁/(6*C₁*R) by positivity)
    (show (0:ℝ)<4/5 by norm_num)
  refine ⟨_,hs,?_⟩
  intro y hy
  have hp := zero_lt_one.trans_le (hs.trans hy)
  have hu := (le_div_iff₀ (by positivity)).mp (h y hy)
  have he := mul_le_mul_of_nonneg_right hu (rpow_pos_of_pos hp ((-1:ℝ)/5)).le
  rw [mul_right_comm,← rpow_add hp,show -(4/5:ℝ)+ -1/5 = -1 by norm_num,rpow_neg_one] at he
  unfold margin
  rw [div_eq_mul_inv C₁]
  linarith

lemma countPositive (hd : D.std B M) (T : Finset ℕ) : 0 ≤ ecount D T := by
  unfold ecount Data.avg expectation
  exact sum_nonneg fun i _ => mul_nonneg (hd.2.2.2.2.2.1.1.1 i) (Nat.cast_nonneg _)

lemma conclude {K R : ℝ} (hd : D.std B M) (hy : 1 ≤ y) (hk : 0 < K) (hr : 0 < R)
    (hc : 0 < C₁) (hs : C₁/y*R ≤ c₁*margin y/6)
    (he : 1 ≤ D.mass*(X y)^(-r)*errorTerm D y)
    (h : -(X y)^(-r)*three D y + c₁*margin y/6*missedNeg D y ≤
      K*D.mass*(X y)^(-r)*errorTerm D y + 36 +
      C₁/y*(R*(1+missed D y+missedNeg D y))) :
    -((K+36+C₁*R)*X y^r/y)*missed D y-(K+36+C₁*R)*D.mass*errorTerm D y ≤ three D y := by
  have hp := zero_lt_one.trans_le hy
  have hx : 0 < X y := exp_pos _
  have hw : 0 ≤ missed D y := add_nonneg (countPositive hd _) (countPositive hd _)
  have hv : 0 ≤ missedNeg D y := countPositive hd _
  have hu := mul_le_mul_of_nonneg_right hs hv
  have hl := mul_le_mul_of_nonneg_right (div_le_self hc.le hy) hr.le
  have hb := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 36+C₁*R)
  have hf := mul_nonneg (div_nonneg (by linarith : 0 ≤ K+36) hp.le) hw
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hx (-r))
  have eq : (X y)^(-r)*(-((K+36+C₁*R)*X y^r/y)*missed D y) =
      -((K+36+C₁*R)/y)*missed D y := by
    rw [← mul_assoc,mul_neg,← mul_div_assoc,mul_left_comm _ (K+36+C₁*R),
      rpow_neg hx.le,inv_mul_cancel₀ (rpow_pos_of_pos hx _).ne',mul_one]
  rw [mul_sub,eq]
  simp only [div_eq_mul_inv] at h hl hu hf ⊢
  linarith

end Level

end
end Manuscript
