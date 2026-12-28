-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.BigFee

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {C₁ c₁ C A K₀ : ℝ} {E : Finset ℕ} {L : ℕ → ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

def workCost (D : Data) (y : ℝ) (T : Finset ℕ) (F : ℕ → ℕ → Block) (i : ℕ) :=
  (∑ j ∈ kept D y T i, (F i j).gain (prev (kept D y T i) j) j) +
    ∑ j ∈ tailSet D y T i, log |1-D.b j/D.κ|

def totalCost (c₁ K₀ : ℝ) := 2*K c₁ K₀+rateCost c₁+2
lemma tailLoss (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) (i : ℕ) :
    -(∑ j ∈ tailSet D y T i, log |1-D.b j/D.κ|) ≤ budget D y T i ∧
    (chargeIndex D y T i:ℝ) ≤ budget D y T i+1 := by
  have hu : mu D y (tailSet D y T i) ≤ budget D y T i :=
    (muMono hp (Ioc_subset_Ioc_left (Nat.zero_le _))).trans (budgetMu hl)
  refine ⟨le_trans ?_ hu,(tagLe hp).trans (by linarith)⟩
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro j _
  have hm : 1/D.κ*D.b j = D.b j/D.κ := by ring
  rw [loss,hm]
  exact (le_max_right _ _).trans (le_add_of_nonneg_left
    (log_nonneg (le_add_of_nonneg_right (by positivity))))

lemma costCompare (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) (hy : 2 ≤ y)
    (hc : 0 < C₁) (hc' : 0 < c₁) (hk : 0 < K₀) (hC : 0 < C) (hA : 0 < A)
    (ha : assembly D y C₁ c₁ A T E L b) (ho : ordinaryFamily D y C₁ c₁ C L)
    (hb : badFamily D y K₀ B) (hi : i ≤ D.n) :
    (∑ j ∈ T.filter (· ≤ i), due D y C₁ c₁ T E b j) ≤
    workCost D y T (selectBlock D y T E L b B) i + totalCost c₁ K₀*budget D y T i +
    C/Λ D y*(kept D y T i).card + 2*A := by
  let R := kept D y T i
  have h₀ := sum_le_sum (s:=R) (fun j hj => keptFee hl hp hy hc hc' hk hC hA ha ho hb hi hj)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at h₀
  have h₁ : ∑ j ∈ R, fee D y (prev R j) j ≤ spent D y T i :=
    le_add_of_nonneg_right (feePos hl hp _ _)
  have h₂ := nextSum (T:=T) hl hp hi
  have h₃ := budgetSpent (i:=i) hl ha.1
  have h₄ := mul_le_mul_of_nonneg_left (add_le_add (h₁.trans h₃) (h₂.trans h₃)) (Kpos hc' hk).le
  have h₅ := bigFee hl hp hy hc hc' ha i
  have h₆ := (tailLoss (T:=T) hl hp i).1
  unfold totalCost workCost
  linarith only [h₀,h₄,h₅,h₆,nearSum R hA]

end Chain

end
end Manuscript
