-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Chunks

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

def outside (D : Data) (y : ℝ) (l : ℕ) := partitionCuts D y l \ better D y

lemma outsideIff : i ∈ outside D y l ↔ i ∈ level D y l ∧
    ∀ j ∈ better D y, i ∉ Ioc (prev (cuts D y) j) j := by
  simp only [outside,mem_sdiff,partitionCuts,mem_filter,mem_Ioo,mem_Ioc]
  constructor
  · rintro ⟨⟨hi,h⟩,hn⟩
    refine ⟨hi,fun j hj hh => h j hj ⟨hh.1,lt_of_le_of_ne hh.2 ?_⟩⟩
    rintro rfl
    exact hn hj
  rintro ⟨hi,h⟩
  refine ⟨⟨hi,fun j hj hh => h j hj ⟨hh.1,hh.2.le⟩⟩,fun hh => h i hh ⟨?_,le_rfl⟩⟩
  exact prevLt _ (mem_Icc.mp (mem_filter.mp (mem_filter.mp hh).1).1).1

lemma outsidePrev (hi : i ∈ outside D y l) (hl : l ≤ 2) :
    prev (level D y l) i = prev (partitionCuts D y l) i := by
  apply le_antisymm <;> apply Finset.sup_le
  · intro v hv
    obtain ⟨hv,hvi⟩ := mem_filter.mp hv
    by_cases h : v ∈ partitionCuts D y l
    · exact lePrev h hvi
    simp only [partitionCuts,mem_filter,hv,true_and,not_forall,not_not] at h
    obtain ⟨j,hj,hv'⟩ := h
    have hji : j < i := lt_of_not_ge fun hh => (outsideIff.mp hi).2 j hj
      (mem_Ioc.mpr ⟨(mem_Ioo.mp hv').1.trans hvi,hh⟩)
    exact (mem_Ioo.mp hv').2.le.trans (lePrev ((partAdmit D y hl).1 (mem_filter.mp hj).1) hji)
  intro v hv
  exact lePrev (mem_filter.mp (mem_filter.mp hv).1).1 (mem_filter.mp hv).2

lemma separate (hj : j ∈ cuts D y) (hk : k ∈ cuts D y)
    (hi : i ∈ Ioc (prev (cuts D y) j) j) (hi' : i ∈ Ioc (prev (cuts D y) k) k) :
    j = k := by
  rcases lt_trichotomy j k with h|h|h
  · exact ((mem_Ioc.mp hi').1.not_ge ((mem_Ioc.mp hi).2.trans (lePrev hj h))).elim
  · exact h
  exact ((mem_Ioc.mp hi).1.not_ge ((mem_Ioc.mp hi').2.trans (lePrev hk h))).elim

lemma partitionSum (D : Data) (y : ℝ) (l i : ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ (level D y l).filter (· ≤ i), f v =
      (∑ j ∈ better D y, ∑ v ∈ (chunk D y l j).filter (· ≤ i), f v) +
      ∑ v ∈ (outside D y l).filter (· ≤ i), f v := by
  let S := fun j => (chunk D y l j).filter (· ≤ i)
  have hp : Set.PairwiseDisjoint (↑(better D y)) S := by
    intro j hj k hk hn
    apply disjoint_left.mpr
    intro v hv hv'
    exact hn (separate (mem_filter.mp hj).1 (mem_filter.mp hk).1
      (mem_filter.mp (mem_filter.mp hv).1).2 (mem_filter.mp (mem_filter.mp hv').1).2)
  have hd : Disjoint ((better D y).biUnion S) ((outside D y l).filter (· ≤ i)) := by
    apply disjoint_left.mpr
    intro v hv hv'
    obtain ⟨j,hj,hh⟩ := mem_biUnion.mp hv
    exact (outsideIff.mp (mem_filter.mp hv').1).2 j hj (mem_filter.mp (mem_filter.mp hh).1).2
  rw [← sum_biUnion hp,← sum_union hd]
  apply sum_congr _ (fun _ _ => rfl)
  ext v
  simp only [mem_union,mem_biUnion,S,chunk,mem_filter,outsideIff]
  grind

end Level

end
end Manuscript
