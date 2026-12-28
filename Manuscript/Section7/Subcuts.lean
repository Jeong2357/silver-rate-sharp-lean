-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Runs
import Manuscript.Section6.Floor

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

lemma partAdmit (D : Data) (y : ℝ) (hl : l ≤ 2) : admissibleT D y (partitionCuts D y l) := by
  constructor
  · intro i hi
    refine mem_filter.mpr ⟨inLevel hi l,?_⟩
    intro j _ h
    exact (mem_Ioo.mp h).1.not_ge (lePrev hi (mem_Ioo.mp h).2)
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp (mem_filter.mp hi).1
  exact mem_filter.mpr ⟨hi,(Runs.threshold hl y).trans_lt h⟩

lemma specialPrev (hj : j ∈ better D y) (hl : l ≤ 2) :
    prev (partitionCuts D y l) j = prev (cuts D y) j := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    obtain ⟨hu,hv⟩ := mem_filter.mp hi
    exact le_of_not_gt (fun hh => (mem_filter.mp hu).2 j hj (mem_Ioo.mpr ⟨hh,hv⟩))
  apply Finset.sup_le
  intro i hi
  exact lePrev ((partAdmit D y hl).1 (mem_filter.mp hi).1) (mem_filter.mp hi).2

lemma within (ha : admissibleT D y T) (hj : j ∈ T) (hu : nxt (cuts D y) D.n j ∈ cuts D y) :
    let u := nxt T D.n j
    u ∈ T ∧ j < u ∧ u ≤ nxt (cuts D y) D.n j := by
  have hh : ∀ i ∈ T, i ≤ D.n := fun i hi => (mem_Icc.mp (mem_filter.mp (ha.2 hi)).1).2
  have hr := nxtGt (cuts D y) (hh _ hj)
  exact ⟨nxtMem hh (ha.1 hu) hr,nxtGt _ (hh _ hj),nxtLe (ha.1 hu) hr⟩

lemma subShort (h : ¬long D y (Ioc i j)) (hk : i ≤ k) (hl : l ≤ j) :
    ¬long D y (Ioc k l) :=
  not_lt.mpr ((sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc hk hl)
    (fun v _ _ => abs_nonneg (D.b v))).trans (le_of_not_gt h))

lemma nextTwo (ha : admissibleT D y T) (hj : j ∈ better D y) :
    let u := nxt T D.n j
    let v := nxt T D.n u
    v ∈ T ∧ u ∈ T ∧ j < u ∧ u < v ∧ ¬long D y (Ioc j u) ∧ ¬long D y (Ioc u v) ∧
    u ≤ nxt (cuts D y) D.n j ∧ ordinaryInput D y j u := by
  obtain ⟨hj,_,hu,hv⟩ := mem_filter.mp hj
  let m := nxt (cuts D y) D.n j
  let u := nxt T D.n j
  have hn : j ≤ D.n := (mem_Icc.mp (mem_filter.mp hj).1).2
  have hm : m ≤ D.n := (mem_Icc.mp (mem_filter.mp hu.1).1).2
  have hs := hu.2.1.1.1
  have hs' := hv.2.1.1.1
  rw [prevNxt hj hn] at hs
  rw [prevNxt hu.1 hm] at hs'
  obtain ⟨ht,hju,hum⟩ := within ha (ha.1 hj) hu.1
  have he := subShort hs le_rfl hum
  have hp : ∀ i ∈ T, i ≤ D.n := fun _ hi => (mem_Icc.mp (mem_filter.mp (ha.2 hi)).1).2
  have hv' : nxt T D.n u ∈ T ∧ ¬long D y (Ioc u (nxt T D.n u)) := by
    rcases lt_or_eq_of_le hum with h|h
    · exact ⟨nxtMem hp (ha.1 hu.1) h,subShort hs hju.le (nxtLe (ha.1 hu.1) h)⟩
    change u = m at h
    rw [h]
    obtain ⟨hh,_,hr⟩ := within ha (ha.1 hu.1) hv.1
    exact ⟨hh,subShort hs' le_rfl hr⟩
  refine ⟨hv'.1,ht,hju,nxtGt _ (hp _ ht),he,hv'.2,hum,hju,hp _ ht,he,
    (mem_filter.mp (ha.2 ht)).2⟩

end Level

end
end Manuscript
