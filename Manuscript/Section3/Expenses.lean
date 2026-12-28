-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Kernel

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open MeasureTheory
namespace Kernel

def bill (b t : ℝ) := if 0 < b then q (t*b) else 0
def expense (b t : ℝ) := log (1+t*|b|)+loss b t

lemma affineLog (b a d : ℝ) :
    IntervalIntegrable (fun t => log (1-t*b)) volume a d := by
  by_cases h : b = 0
  · subst b; simp
  simpa only [mul_div_cancel_right₀ _ h] using
    (logInt (a*b) (d*b)).comp_mul_right (c:=b)

lemma expLog (b a d : ℝ) :
    IntervalIntegrable (fun t => log (1+t*|b|)) volume a d := by
  simpa only [mul_neg,sub_neg_eq_add] using affineLog (-|b|) a d

lemma expenseInt (b a d : ℝ) : IntervalIntegrable (expense b) volume a d := by
  apply (expLog b a d).add
  have ht := affineLog b a d
  have he : loss b = fun t => (|log (1-t*b)| - log (1-t*b)) * (1/2) := by
    ext t
    rw [loss,log_abs]
    rcases le_total 0 (log (1-t*b)) with h|h
    · rw [abs_of_nonneg h,max_eq_left (by linarith)];ring
    rw [abs_of_nonpos h,max_eq_right (by linarith)];ring
  rw [he]
  exact (ht.abs.sub ht).mul_const _

lemma billInt (b a d : ℝ) : IntervalIntegrable (bill b) volume a d := by
  change IntervalIntegrable (fun t => bill b t) volume a d
  by_cases h : 0 < b
  · simp only [bill, if_pos h, q]
    have ht := expLog b a d
    rw [abs_of_pos h] at ht
    exact ht.sub (affineLog b a d)
  simp only [bill, if_neg h]
  exact intervalIntegrable_const

lemma billEq (b : ℝ) {t : ℝ} (ht : 0 < t) :
    bill b t = log (1+t*|b|)-log |1-t*b| := by
  rw [log_abs,bill]
  split
  next h => rw [abs_of_pos h];rfl
  next h => rw [abs_of_nonpos (not_lt.mp h),mul_neg,← sub_eq_add_neg,sub_self]

lemma lossBound (b : ℝ) {t : ℝ} (ht : 0 < t) :
    loss b t ≤ bill b t := by
  have h : 0 ≤ bill b t := by
    unfold bill
    split
    next hb => exact q_pos (mul_pos ht hb).le
    exact le_rfl
  refine max_le h ?_
  rw [billEq b ht]
  linarith [log_nonneg (show 1 ≤ 1+t*|b| by exact le_add_of_nonneg_right (by positivity))]

lemma sandwich (b : ℝ) {t : ℝ} (ht : 0 < t) :
    -log |1-t*b| ≤ bill b t ∧ expense b t ≤ 2*bill b t+log |1-t*b| := by
  have h := lossBound b ht
  have he := billEq b ht
  unfold expense
  exact ⟨(le_max_right _ _).trans h,by linarith⟩

lemma divInt {a d : ℝ} (ha : 0 < a) (had : a ≤ d) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a d) :
    IntervalIntegrable (fun t => f t / t) volume a d := by
  simp only [div_eq_mul_inv]
  apply hf.mul_continuousOn
  apply continuousOn_id.inv₀
  rw [Set.uIcc_of_le had]
  exact fun _ h => (ha.trans_le h.1).ne'

lemma billEstimate {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (haA : a ≤ 1/A) (b : ℝ) :
    (∫ t in a..1/A, bill b t/t) ≤ C/A*min (max b 0) A := by
  by_cases h : 0 < b
  · simp only [bill,if_pos h]
    exact singleStep ha hA haA h
  simp [bill,h,max_eq_right (not_lt.mp h),min_eq_left hA.le]

def cost (l : List ℝ) (g : ℝ → ℝ → ℝ) (t : ℝ) := (l.map fun b => g b t).sum/t
lemma costCons (l : List ℝ) (g : ℝ → ℝ → ℝ) (b : ℝ) :
    cost (b::l) g = fun t => g b t/t + cost l g t := by
  ext t
  simp [cost,add_div]

lemma costInt {a d : ℝ} (ha : 0 < a) (had : a ≤ d) (l : List ℝ)
    (g : ℝ → ℝ → ℝ) (hg : ∀ b, IntervalIntegrable (g b) volume a d) :
    IntervalIntegrable (cost l g) volume a d := by
  induction l with
  | nil => rw [show cost [] g = fun _ => 0 by ext; simp [cost]];exact intervalIntegrable_const
  | cons b l ih => rw [costCons]; exact (divInt ha had (hg b)).add ih

lemma listEstimate {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (haA : a ≤ 1/A) (l : List ℝ) :
    (∫ t in a..1/A, cost l bill t) ≤ C/A*(l.map fun b => min (max b 0) A).sum := by
  induction l with
  | nil => simp [cost]
  | cons b l ih =>
    rw [costCons,intervalIntegral.integral_add (divInt ha haA (billInt b _ _))
      (costInt ha haA _ _ (fun b => billInt b _ _)),List.map_cons,List.sum_cons,mul_add]
    exact add_le_add (billEstimate ha hA haA b) ih

lemma listSandwich (l : List ℝ) {t : ℝ} (ht : 0 < t) :
    let f := (l.map fun b => log |1-t*b|).sum
    let a := (l.map fun b => bill b t).sum;
    -f ≤ a ∧ (l.map fun b => expense b t).sum ≤ 2*a+f := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.map_cons,List.sum_cons] at *
    constructor <;> linarith [(sandwich b ht).1,(sandwich b ht).2,ih.1,ih.2]
end Kernel

end
end Manuscript
