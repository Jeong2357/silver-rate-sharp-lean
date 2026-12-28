-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.BadFee

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {C₁ c₁ C A K₀ : ℝ} {E : Finset ℕ} {L : ℕ → ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

def due (D : Data) (y C₁ c₁ : ℝ) (T E : Finset ℕ) (b : ℕ → Block) (j : ℕ) :=
  if j ∈ E then (b j).gain (prev T j) j else tau D y C₁ c₁ (prev T j) j

def nearEnd (R : Finset ℕ) (A : ℝ) (j : ℕ) :=
  if 2 ≤ (R.filter (j < ·)).card then 0 else A

lemma nearSum (R : Finset ℕ) (ha : 0 < A) : ∑ j ∈ R, nearEnd R A j ≤ 2*A := by
  let S := R.filter fun j => ¬2 ≤ (R.filter (j < ·)).card
  have he : ∑ j ∈ R, nearEnd R A j = ∑ _ ∈ S, A := by
    simp only [nearEnd,S,sum_filter,ite_not]
  rw [he,sum_const,nsmul_eq_mul]
  have hc : S.card ≤ 2 := by
    rcases S.eq_empty_or_nonempty with h|h
    · simp [h]
    let v := S.min' h
    have ht : S ⊆ insert v (R.filter (v < ·)) := by
      intro j hj
      rcases (min'_le S j hj).eq_or_lt with he|he
      · exact mem_insert.mpr (Or.inl he.symm)
      exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_filter.mp hj).1,he⟩)
    have h₀ : ¬2 ≤ (R.filter (v < ·)).card := (mem_filter.mp (S.min'_mem h)).2
    have h₁ := (card_le_card ht).trans (card_insert_le v _)
    omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha.le

lemma keptFee (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) (hy : 2 ≤ y)
    (hc : 0 < C₁) (hc' : 0 < c₁) (hk : 0 < K₀) (hC : 0 < C) (hA : 0 < A)
    (ha : assembly D y C₁ c₁ A T E L b) (ho : ordinaryFamily D y C₁ c₁ C L)
    (hb : badFamily D y K₀ B) (hi : i ≤ D.n) (hj : j ∈ kept D y T i) :
    let R := kept D y T i
    let k := prev R j
    let l := afterEnd D y T i j
    due D y C₁ c₁ T E b j ≤ (selectBlock D y T E L b B i j).gain k j+
      K c₁ K₀*(fee D y k j+fee D y j l) + C/Λ D y + nearEnd R A j := by
  intro R k l
  have hf := mul_nonneg (Kpos hc' hk).le (add_nonneg (feePos hl hp k j) (feePos hl hp j l))
  have he : 0 ≤ nearEnd R A j := by unfold nearEnd;split <;> linarith
  have hq := div_pos hC (by linarith : 0 < Λ D y)
  unfold due
  by_cases hr : replaceAt D y T i j
  · rw [if_neg (fun h => specialShort ha hi hj h hr)]
    exact (badFee hl hp hy hc hc' hk ha hb hi hj hr).trans
      (le_trans (le_add_of_nonneg_right hq.le) (le_add_of_nonneg_right he))
  have hs := (not_or.mp hr).1
  have hu : k = prev T j := shortPrev hj hs
  have hh := (ho _ _ (shortInput ha.1 hj hs)).2.2.2.1
  change tau D y C₁ c₁ k j - C/Λ D y ≤ (L k j).gain k j at hh
  rw [pickedOther hr]
  change (if j ∈ E then _ else _) ≤ (if j ∈ E ∧ 2 ≤ (R.filter (j < ·)).card then b j else L k j).gain k j+_+_+_
  by_cases hm : j ∈ E
  · rw [if_pos hm]
    have hv := (ha.2.2 j hm).2.2.2.2.2.2.2.2.2.2.2.2.2
    by_cases ht : 2 ≤ (R.filter (j < ·)).card
    · rw [if_pos ⟨hm,ht⟩,← hu]
      linarith
    rw [if_neg (fun h => ht h.2),nearEnd,if_neg ht]
    rw [← hu] at hv ⊢
    linarith
  rw [if_neg hm,if_neg (fun h => hm h.1),← hu]
  linarith

end Chain

end
end Manuscript
