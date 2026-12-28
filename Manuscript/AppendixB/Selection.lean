-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Definitions

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma normalizedMoment {n : ℕ} {κ : ℝ} {h : Fin n → ℝ} {w : Time n → ℝ}
    (hw : random κ 1 h w) (u : Trial 1 (1/κ)) (ho : u.o = 0) (hx : u.x ≠ 0) :
    expectation w (fun i => (relative (κ := κ) h u i)^2) ≤ 1 := by
  have hu := hw.2 u
  simp only [expectation, distSq, ho, sub_zero, one_mul] at hu
  simp only [expectation, relative, div_pow, ← mul_div_assoc, ← sum_div]
  exact (div_le_one (by positivity)).mpr hu

lemma selectedMoment {n m : ℕ} {κ : ℝ} {h : Fin n → ℝ} {w : Time n → ℝ}
    (hw : random κ 1 h w) (z : Fin m → Trial 1 (1/κ)) (t : Fin m → ℝ)
    (hz : ∀ a, (z a).o = 0 ∧ (z a).x ≠ 0) (ht : ∀ a, 0 < t a) (hs : ∑ a, t a ≤ 1)
    (pick : Time n → Fin m) :
    expectation w (fun i => t (pick i)*(relative (κ := κ) h (z (pick i)) i)^2) ≤ 1 := by
  let e (i : Time n) (a : Fin m) := w i*(t a*(relative (κ := κ) h (z a) i)^2)
  calc
    _ ≤ ∑ i, ∑ a, e i a := by
      apply sum_le_sum
      intro i _
      exact single_le_sum (f := e i)
        (fun a _ => mul_nonneg (hw.1.1 i) (mul_nonneg (ht a).le (sq_nonneg _))) (mem_univ _)
    _ = ∑ a, t a * expectation w (fun i => (relative (κ := κ) h (z a) i)^2) := by
      rw [sum_comm]
      simp only [expectation, mul_sum, e, mul_left_comm]
    _ ≤ ∑ a, t a := sum_le_sum fun a _ =>
      mul_le_of_le_one_right (ht a).le (normalizedMoment hw _ (hz a).1 (hz a).2)
    _ ≤ 1 := hs

lemma jensenLog {n : ℕ} {w f : Time n → ℝ} (hw : law w)
    (hf : ∀ i, 0 < w i → 0 < f i) (hs : expectation w f ≤ 1) :
    expectation w (fun i => log (f i)) ≤ 0 := by
  calc
    _ ≤ ∑ i, w i*(f i - 1) := by
      apply sum_le_sum
      intro i _
      rcases (hw.1 i).eq_or_lt with hi|hi
      · simp [← hi]
      exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (hf i hi)) hi.le
    _ = expectation w f - 1 := by simp only [mul_sub,mul_one,sum_sub_distrib,hw.2,expectation]
    _ ≤ 0 := sub_nonpos.mpr hs

theorem several : SeveralFunctions := by
  intro κ _ n h w hw m z t hz ht hs pick
  by_cases hzero : ∃ i, 0 < w i ∧ relative (κ := κ) h (z (pick i)) i = 0
  · exact .inl hzero
  right
  let q (i : Time n) := relative (κ := κ) h (z (pick i)) i
  have hn : ∀ i, 0 < w i → q i ≠ 0 := fun i hi he => hzero ⟨i,hi,he⟩
  have hj := jensenLog hw.1 (fun i hi => mul_pos (ht (pick i)) (sq_pos_of_ne_zero (hn i hi)))
    (selectedMoment hw z t hz ht hs pick)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), ← sub_nonpos]
  apply le_trans _ hj
  unfold expectation
  rw [sum_mul, ← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rcases (hw.1.1 i).eq_or_lt with hi|hi
  · simp [← hi]
  change w i*log (q i)*2 - w i*log (1/t (pick i)) ≤ w i*log (t (pick i) * (q i)^2)
  rw [one_div, log_inv, log_mul (ht _).ne' (pow_ne_zero _ (hn i hi)), log_pow]
  push_cast
  exact le_of_eq (by ring)

end
end Manuscript
