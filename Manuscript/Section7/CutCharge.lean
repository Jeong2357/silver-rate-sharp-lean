-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Three

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

def prefixCuts (D : Data) (y : ℝ) (i : ℕ) := (cuts D y).filter (· ≤ i)
def interior (D : Data) (y : ℝ) (j : ℕ) := Ioc (prev (cuts D y) j) j
def secondary (D : Data) (y : ℝ) :=
  (level D y 2).filter (fun v => D.b v ≤ X y ∧ ¬regular D v)
def extra (D : Data) (y : ℝ) (i : ℕ) := (secondary D y).filter (· ≤ i)
def truncated (D : Data) (f : ℕ → ℝ) :=
  D.avg (fun i => ∑ v ∈ Icc 1 i, f v)

lemma cutTotal {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (D : Data) (y : ℝ) (i : ℕ) :
    ∑ j ∈ prefixCuts D y i, ∑ v ∈ interior D y j, f v ≤ ∑ v ∈ Icc 1 i, f v := by
  have h : Set.PairwiseDisjoint (↑(prefixCuts D y i)) (interior D y) := by
    intro j hj k hk hn
    exact disjoint_left.mpr fun _ hv hv' =>
      hn (Level.separate (mem_filter.mp hj).1 (mem_filter.mp hk).1 hv hv')
  rw [← sum_biUnion h]
  apply sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => hf v)
  intro v hv
  obtain ⟨j,hj,hv⟩ := mem_biUnion.mp hv
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hv
  exact mem_Icc.mpr ⟨by omega,hb.trans (mem_filter.mp hj).2⟩

lemma endTotal {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hz : f 0 = 0) (D : Data) (y : ℝ) (i : ℕ) :
    (∑ j ∈ prefixCuts D y i, f (prev (cuts D y) j)) +
      (∑ j ∈ extra D y i, f j) ≤ ∑ v ∈ Icc 1 i, f v := by
  let R := prefixCuts D y i
  let g := prev (cuts D y)
  have hl (j : ℕ) (hj : j ∈ R) : g j < j :=
    prevLt _ (mem_Icc.mp (mem_filter.mp (mem_filter.mp hj).1).1).1
  have hin : Set.InjOn g (↑R) := by
    intro j hj k hk e
    rcases lt_trichotomy j k with h|h|h
    · exact ((hl j hj).not_ge ((lePrev (mem_filter.mp hj).1 h).trans_eq e.symm)).elim
    · exact h
    exact ((hl k hk).not_ge ((lePrev (mem_filter.mp hk).1 h).trans_eq e)).elim
  have he (j : ℕ) (hj : j ∈ extra D y i) : j ∈ Icc 1 i ∧ j ∉ cuts D y := by
    obtain ⟨hj,hi⟩ := mem_filter.mp hj
    obtain ⟨hj,h,_⟩ := mem_filter.mp hj
    exact ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,hi⟩,
      fun hh => (mem_filter.mp hh).2.not_ge h⟩
  have hd : Disjoint (R.image g) (extra D y i) := by
    apply disjoint_left.mpr
    intro j hj hk
    obtain ⟨k,hk',rfl⟩ := mem_image.mp hj
    obtain ⟨hh,hn⟩ := he _ hk
    exact hn (Geometry.cutMember (mem_filter.mp hk').1 rfl (Nat.ne_zero_of_lt (mem_Icc.mp hh).1))
  rw [← sum_image hin,← sum_union hd,← zero_add (∑ v ∈ Icc 1 i, f v),← hz,
    ← sum_insert (show 0 ∉ Icc 1 i by simp)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => hf v)
  intro v hv
  rcases mem_union.mp hv with hm|hm
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
    have hh := (hl j hj).le.trans (mem_filter.mp hj).2
    simp only [mem_insert,mem_Icc]
    omega
  exact mem_insert_of_mem (he v hm).1

end Few

end
end Manuscript
