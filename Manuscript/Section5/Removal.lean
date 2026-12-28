-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Neighbours

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

def state (D : Data) (σ v : ℕ) (S : Finset ℕ) : Prop :=
  v ∈ S ∧ ∀ j, j ∈ S ↔ j ∈ Icc 1 σ ∧
    (D.b v < D.b j ∨ D.b v = D.b j ∧ j ≤ v)

lemma previous (hs : σ ≤ D.n) (h : state D σ v S) : prev S v = before D v := by
  have hv := mem_Icc.mp ((h.2 v).mp h.1).1
  unfold before prev
  congr 1
  ext i
  simp only [mem_filter,h.2,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hi,hi'⟩,hh|hh⟩,ht⟩
    · exact ⟨⟨⟨hi,hi'.trans hs⟩,hh.le⟩,ht⟩
    exact ⟨⟨⟨hi,hi'.trans hs⟩,hh.1.le⟩,ht⟩
  rintro ⟨⟨⟨hi,_⟩,hh⟩,ht⟩
  exact ⟨⟨⟨hi,ht.le.trans hv.2⟩,hh.lt_or_eq.imp_right (fun he => ⟨he,ht.le⟩)⟩,ht⟩

lemma afterLe (hs : σ ≤ D.n) (h : state D σ v S) (hj : j ∈ S) (hvj : v < j) :
    afterCut D v ≤ j := by
  obtain ⟨⟨hj₁,hj₂⟩,hj'⟩ := (show (1 ≤ j ∧ j ≤ σ) ∧ _ from
    ⟨mem_Icc.mp ((h.2 j).mp hj).1,((h.2 j).mp hj).2⟩)
  exact nxtLe (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj₁,hj₂.trans hs⟩,
    hj'.resolve_right fun hc => hvj.not_ge hc.2⟩) hvj

lemma afterMem (hs : σ ≤ D.n) (h : state D σ v S) (hu : afterCut D v ≤ σ) :
    afterCut D v ∈ S.erase v := by
  have hv := mem_Icc.mp ((h.2 v).mp h.1).1
  have h₁ := after_gt (D:=D) (hv.2.trans hs)
  exact mem_erase.mpr ⟨h₁.ne',(h.2 _).mpr ⟨mem_Icc.mpr ⟨hv.1.trans h₁.le,hu⟩,
    Or.inl (next_val (hu.trans hs))⟩⟩

lemma changePrev (hs : σ ≤ D.n) (h : state D σ v S) :
    prev S (afterCut D v) = v ∧ prev (S.erase v) (afterCut D v) = before D v := by
  have hv := mem_Icc.mp ((h.2 v).mp h.1).1
  have ht := after_gt (D:=D) (hv.2.trans hs)
  have hi (i : ℕ) (hi : i ∈ S) (hu : i < afterCut D v) : i ≤ v :=
    le_of_not_gt fun hv' => hu.not_ge (afterLe hs h hi hv')
  refine ⟨prevEq h.1 ht hi,?_⟩
  rw [← previous hs h]
  unfold prev
  congr 1
  ext i
  simp only [mem_filter,mem_erase]
  exact ⟨fun hh => ⟨hh.1.2,(hi i hh.1.2 hh.2).lt_of_ne hh.1.1⟩,
    fun hh => ⟨⟨hh.2.ne,hh.1⟩,hh.2.trans ht⟩⟩

lemma otherPrev (hs : σ ≤ D.n) (h : state D σ v S) (hj : j ∈ S.erase v)
    (hu : j ≠ afterCut D v) : prev (S.erase v) j = prev S j := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hj
  rcases hne.lt_or_gt with hj|hj
  · unfold prev
    congr 1
    ext i
    simp only [mem_filter,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨(h.2.trans hj).ne,h.1⟩,h.2⟩⟩
  have ht := (afterLe hs h hm hj).lt_of_ne hu.symm
  have hv := mem_Icc.mp ((h.2 v).mp h.1).1
  have hw := afterMem hs h (ht.le.trans (mem_Icc.mp ((h.2 j).mp hm).1).2)
  apply le_antisymm
  · exact Finset.sup_le fun i hi => lePrev (mem_erase.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2
  apply Finset.sup_le
  intro i hi
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  by_cases he : i = v
  · subst i
    exact (after_gt (D:=D) (hv.2.trans hs)).le.trans (lePrev hw ht)
  exact lePrev (mem_erase.mpr ⟨he,hi'⟩) hi''

end Upper

end
end Manuscript
