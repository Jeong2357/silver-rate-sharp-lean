-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.DrawGain

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

def slot (n : ℕ) : ℝ := 1/(((n:ℝ)+1)*(n+2))
def bit (d : ℕ) : ℝ := 1/(2:ℝ)^(d+1)
def prior (t : ℕ × ℕ) := slot t.1 * bit t.2
lemma slotPos (n : ℕ) : 0 < slot n := by unfold slot;positivity
lemma bitPos (d : ℕ) : 0 < bit d := by unfold bit;positivity
lemma priorPos (t : ℕ × ℕ) : 0 < prior t := mul_pos (slotPos _) (bitPos _)

lemma slots (n : ℕ) : ∑ i ∈ range n, slot i = 1-1/((n:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,slot,Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring]
    field_simp
    <;> ring

lemma bits (d : ℕ) : ∑ i ∈ range d, bit i = 1-1/(2:ℝ)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,ih,bit,pow_succ]
    field_simp
    <;> ring

lemma priorSum (T : Finset (ℕ × ℕ)) : ∑ t ∈ T, prior t ≤ 1 := by
  let m := T.sup Prod.fst + 1
  let d := T.sup Prod.snd + 1
  have h : T ⊆ range m ×ˢ range d := fun t ht =>
    mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.fst) ht)),
      mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=Prod.snd) ht))⟩
  apply (sum_le_sum_of_subset_of_nonneg h (fun t _ _ => (priorPos t).le)).trans
  rw [sum_product]
  simp only [prior,← mul_sum,← sum_mul]
  apply mul_le_one₀ _ (sum_nonneg (fun i _ => (bitPos i).le)) _
  · rw [slots]; exact sub_le_self _ (by positivity)
  rw [bits]; exact sub_le_self _ (by positivity)

lemma priorLog (t : ℕ × ℕ) :
    log (1/prior t)/2 ≤ 1+t.2+log ((t.1:ℝ)+2) := by
  have he : 1/prior t = ((t.1:ℝ)+1)*(t.1+2)*2^(t.2+1) := by
    unfold prior slot bit; field_simp
  rw [he,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith [log_le_log (by positivity : 0 < (t.1:ℝ)+1) (by linarith : (t.1:ℝ)+1 ≤ t.1+2),
    mul_le_mul_of_nonneg_left (show log 2 ≤ 2 by linarith [Real.log_two_lt_d9])
      (show 0 ≤ (t.2:ℝ)+1 by positivity)]

end Chain

end
end Manuscript
