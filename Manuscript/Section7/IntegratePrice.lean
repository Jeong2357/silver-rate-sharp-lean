-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.RareCases

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma truncatedMarked (D : Data) (a b : ℝ) (f : ℕ → ℝ) :
    truncated D (marked D a b f) = weight D a b f := by
  simp only [truncated,marked,weight,sum_filter]
lemma truncatedN (D : Data) (x : ℝ) :
    truncated D (fun j => tagCount (D.b j) x) = N D.h D.w x := by
  unfold truncated Data.avg N expectation
  exact sum_congr rfl fun i _ => congrArg (D.w i * ·) (countEq D i.val (Nat.le_of_lt_succ i.isLt) x).symm

lemma exchange (D : Data) (f : ℝ → ℕ → ℝ)
    (h : ∀ j, IntervalIntegrable (fun y => base D y*f y j) volume s t) :
    IntervalIntegrable (fun y => base D y*truncated D (f y)) volume s t ∧
    (∫ y in s..t, base D y*truncated D (f y)) =
      truncated D (fun j => ∫ y in s..t, base D y*f y j) := by
  have hi (i : ℕ) (_ : i ≤ D.n) :
      IntervalIntegrable (fun y => ∑ j ∈ Icc 1 i, base D y*f y j) volume s t := by
    simpa only [sum_fn] using! IntervalIntegrable.sum (Icc 1 i) (fun j _ => h j)
  have hh := avgIntegral D _ hi
  have he (i : ℕ) : (∫ y in s..t, ∑ j ∈ Icc 1 i, base D y*f y j) = ∑ j ∈ Icc 1 i, ∫ y in s..t, base D y*f y j := intervalIntegral.integral_finsetSum (fun j _ => h j)
  simp only [he] at hh
  simp only [← mul_sum,avgMul] at hh
  exact hh

lemma rareSum (hd : D.std B M) (hs : 4 ≤ s) (ht : s ≤ t) (hh : t < log D.H) :
    (∫ y in s..t, base D y*truncated D (rareStep D y)) ≤
      4*(s^((-5:ℝ)/6)*weight D (s-log s) s (fun _ => 1) +
        s^((-1:ℝ)/30)*weight D s t (deviation D) +
        base D t*N D.h D.w (X t)) := by
  rw [(exchange D (rareStep D) (fun j => rareInt D j (by linarith) ht)).2]
  have hv := avgMono (f:=fun i => ∑ j ∈ Icc 1 i, ∫ y in s..t, base D y*rareStep D y j)
    hd.2.2.2.2.2.1.1 (fun i _ => sum_le_sum (fun j _ => rareCases hs ht hh j))
  simp only [truncated,← mul_sum,sum_add_distrib,avgMul,avgSum] at hv ⊢
  rw [← truncatedMarked,← truncatedMarked,← truncatedN]
  exact hv

end Few

end
end Manuscript
