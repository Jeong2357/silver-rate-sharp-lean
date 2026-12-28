-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Mean
import Manuscript.Section7.NegativeCost

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

def correction (D : Data) (y : ℝ) (a : ℕ → Five) (l : ℕ) :=
  D.avg (special D y (θ D y a l)) - D.avg (special D y (μ D y a))

lemma weighted {a : ℕ → Five} (hf : ∀ j ∈ better D y, fine D y A (a j) ∧ (a j).u.j = j) :
    correction D y a 0/6+correction D y a 1/2+correction D y a 2/3 = 0 := by
  have h (i : ℕ) : special D y (μ D y a) i =
      6⁻¹*special D y (θ D y a 0) i+2⁻¹*special D y (θ D y a 1) i+
      3⁻¹*special D y (θ D y a 2) i := by
    unfold special
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    simp only [μ,θ,row,meanIdentity D y _ (hf _ (mem_filter.mp hj).1).1.1.1.1]
    ring
  have he := congrArg D.avg (funext h)
  rw [avgSum,avgSum,avgMul,avgMul,avgMul] at he
  unfold correction
  linarith

lemma combine {a : ℕ → Five} (hd : D.std B M) (hp : 0 < y) (hc : 0 < C₁) (hq : 0 < c₁)
    (hs : ∀ j ∈ negatives D y, sumPos D (prev (cuts D y) j) j ≤ 6*X y)
    (hf : ∀ j ∈ better D y, fine D y A (a j) ∧ (a j).u.j = j)
    (hl : l ≤ 2) :
    D.avg (fun i => ∑ v ∈ (level D y l).filter (· ≤ i), summand D y l v) +
      bonus c₁ y l*missedNeg D y ≤
    D.avg (fun i => ∑ j ∈ (partitionCuts D y l).filter (· ≤ i),
      if j ∈ better D y then μ D y a j else tau D y C₁ c₁ (prev (partitionCuts D y l) j) j) +
      correction D y a l + 36 + C₁/y*ecount D (outside D y l) := by
  have hw := hd.2.2.2.2.2.1.1
  have hr (i : ℕ) (hi : i ≤ D.n) :
      (∑ v ∈ (level D y l).filter (· ≤ i), summand D y l v) +
        bonus c₁ y l*((negatives D y).filter (· ≤ i)).card ≤
      (special D y (θ D y a l) i+36) +
        (simple D y C₁ c₁ l i + C₁/y*((outside D y l).filter (· ≤ i)).card) := by
    rw [partitionSum,add_assoc]
    exact add_le_add (truncated hf hl hi) (ordinaryCost hp hc hq hs hl i)
  have hv := avgMono hw hr
  rw [avgSum,avgMul,avgSum,avgSum,avgConst hw,avgSum,avgMul] at hv
  simp only [separateCost hl,avgSum,correction,ecount,missedNeg]
  unfold negatives at hv
  linarith

end Level

end
end Manuscript
