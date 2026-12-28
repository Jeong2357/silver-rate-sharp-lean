-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Scales

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {y : ℝ} {T S : Finset ℕ} {n j k i u : ℕ}

lemma prevLt (S : Finset ℕ) (hj : 1 ≤ j) : prev S j < j := by
  unfold prev
  apply lt_of_le_of_lt _ (show j-1 < j by omega)
  exact Finset.sup_le fun _ hm => Nat.le_sub_one_of_lt (mem_filter.mp hm).2

lemma lePrev (h : k ∈ S) (hk : k < j) : k ≤ prev S j :=
  le_sup (f:=id) (mem_filter.mpr ⟨h,hk⟩)

lemma prevEq (hk : k ∈ S) (hkj : k < j) (h : ∀ i ∈ S, i < j → i ≤ k) : prev S j = k := by
  refine le_antisymm ?_ (lePrev hk hkj)
  unfold prev
  exact Finset.sup_le fun i hi => h i (mem_filter.mp hi).1 (mem_filter.mp hi).2

lemma nxtGt (S : Finset ℕ) (hj : j ≤ n) : j < nxt S n j := by
  have h : (S.filter (j < ·)).sup (fun i => n+1-i) ≤ n-j := by
    apply Finset.sup_le
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  unfold nxt
  omega

lemma nxtLe (hu : u ∈ S) (hju : j < u) : nxt S n j ≤ u := by
  have h : n+1-u ≤ (S.filter (j < ·)).sup (fun i => n+1-i) := le_sup (f:=fun i => n+1-i) (mem_filter.mpr ⟨hu,hju⟩)
  unfold nxt
  omega

lemma nxtMem (hs : ∀ i ∈ S, i ≤ n) (hu : u ∈ S) (hju : j < u) :
    nxt S n j ∈ S := by
  obtain ⟨a,ha,he⟩ := exists_mem_eq_sup (S.filter (j < ·))
    ⟨u,mem_filter.mpr ⟨hu,hju⟩⟩ (fun i => n+1-i)
  have ha' := (mem_filter.mp ha).1
  have hn := hs a ha'
  unfold nxt
  rw [he,show n+1-(n+1-a)=a by omega]
  exact ha'

lemma prevNxt (hj : j ∈ S) (hn : j ≤ n) : prev S (nxt S n j) = j := by
  apply prevEq hj (nxtGt _ hn)
  intro i hi ht
  exact le_of_not_gt fun hh => ht.not_ge (nxtLe hi hh)

lemma keptSub (D : Data) (y : ℝ) (T : Finset ℕ) (i : ℕ) : kept D y T i ⊆ T :=
  filter_subset _ _
lemma keptLe (hj : j ∈ kept D y T i) : j ≤ i := (mem_filter.mp hj).2.1
lemma keptY (hj : j ∈ kept D y T i) : D.b j ≤ Y D y := (mem_filter.mp hj).2.2
lemma keptMono (D : Data) (y : ℝ) (T : Finset ℕ) : Monotone (kept D y T) := by
  intro i u hi j hj
  exact mem_filter.mpr ⟨keptSub _ _ _ _ hj,(keptLe hj).trans hi,keptY hj⟩

lemma keptEq (ht : tag D y T i = tag D y T u) : kept D y T i = kept D y T u := by
  have he : (kept D y T i).card = (kept D y T u).card := congrArg Prod.fst ht
  rcases le_total i u with hh|hh
  · exact eq_of_subset_of_card_le (keptMono D y T hh) he.ge
  exact (eq_of_subset_of_card_le (keptMono D y T hh) he.le).symm

lemma shortBound {J : Finset ℕ} (hs : ¬long D y J) (hv : u ∈ J) :
    |D.b u| ≤ Y D y :=
  (single_le_sum (f:=fun v => |D.b v|) (fun _ _ => abs_nonneg _) hv).trans (le_of_not_gt hs)

lemma shortPrev (hj : j ∈ kept D y T i) (hs : ¬long D y (Ioc (prev (kept D y T i) j) j)) :
    prev (kept D y T i) j = prev T j := by
  apply le_antisymm
  · unfold prev
    apply Finset.sup_le
    intro v hv
    obtain ⟨hv',h⟩ := mem_filter.mp hv
    exact lePrev (keptSub _ _ _ _ hv') h
  unfold prev
  apply Finset.sup_le
  intro v hv
  obtain ⟨hv',h⟩ := mem_filter.mp hv
  change v ≤ prev (kept D y T i) j
  by_contra! h'
  have hvY := (le_abs_self _).trans (shortBound hs (mem_Ioc.mpr ⟨h',h.le⟩))
  exact h'.not_ge (lePrev (mem_filter.mpr ⟨hv',h.le.trans (keptLe hj),hvY⟩) h)

lemma shortInput (ht : admissibleT D y T) (hj : j ∈ kept D y T i)
    (hs : ¬long D y (Ioc (prev (kept D y T i) j) j)) :
    ordinaryInput D y (prev (kept D y T i) j) j := by
  obtain ⟨hn,hb⟩ := mem_filter.mp (ht.2 (keptSub _ _ _ _ hj))
  obtain ⟨h₀,h₁⟩ := mem_Icc.mp hn
  exact ⟨prevLt _ h₀,h₁,hs,hb⟩

lemma lastEq (hi : i ≤ D.n) (hj : j ∈ kept D y T i)
    (hn : nxt (kept D y T i) D.n j ∉ kept D y T i) :
    (kept D y T i).sup id = j := by
  apply le_antisymm _ (le_sup (f:=id) hj)
  apply Finset.sup_le
  intro v hv
  exact le_of_not_gt fun h => hn (nxtMem (fun _ h' => (keptLe h').trans hi) hv h)

end
end Manuscript
