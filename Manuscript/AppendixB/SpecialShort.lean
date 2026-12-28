-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.AllBlocks

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {C₁ c₁ C A K₀ : ℝ} {E : Finset ℕ} {L : ℕ → ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

lemma endShort (ha : assembly D y C₁ c₁ A T E L b) (hj : j ∈ E) :
    D.b j ≤ Y D y := by
  have ht := ha.1.2 (ha.2.1 hj)
  have hv := (mem_Icc.mp (mem_filter.mp ht).1).1
  have hs := (ha.2.2 j hj).2.2.2.2.2.2.2.1
  exact (le_abs_self _).trans (shortBound hs (mem_Ioc.mpr ⟨prevLt _ hv,le_rfl⟩))

lemma specialShort (ha : assembly D y C₁ c₁ A T E L b) (hi : i ≤ D.n)
    (hj : j ∈ kept D y T i) (he : j ∈ E) : ¬replaceAt D y T i j := by
  obtain ⟨_,hu,hju,_,_,_,_,hs,ht,_,hk,_⟩ := ha.2.2 j he
  have h₁ : prev (kept D y T i) j = prev T j := by
    unfold prev
    apply le_antisymm
    · exact Finset.sup_le fun v hv => lePrev (keptSub _ _ _ _ (mem_filter.mp hv).1) (mem_filter.mp hv).2
    rcases (T.filter (· < j)).eq_empty_or_nonempty with h|h
    · rw [h,sup_empty];exact bot_le
    obtain ⟨v,hv,he'⟩ := exists_mem_eq_sup _ h id
    obtain ⟨hm,hv'⟩ := mem_filter.mp hv
    have hn := (mem_Icc.mp (mem_filter.mp (ha.1.2 hm)).1).1
    have hb : D.b v ≤ Y D y := by
      have hh : prev T j = v := he'
      rw [hh] at hk
      exact hk (by omega)
    rw [he']
    exact lePrev (mem_filter.mpr ⟨hm,hv'.le.trans (keptLe hj),hb⟩) hv'
  have h₂ : afterEnd D y T i j ≤ nxt T D.n j := by
    unfold afterEnd
    dsimp only
    split
    next h => exact (nextSame hi hj h hu hju rfl ht).le
    next h =>
      by_contra! h'
      have hh := (le_abs_self _).trans (shortBound ht (mem_Ioc.mpr ⟨hju,le_rfl⟩))
      have hv : nxt T D.n j ∈ kept D y T i := mem_filter.mpr ⟨hu,h'.le,hh⟩
      exact h (nxtMem (fun _ h => (keptLe h).trans hi) hv hju)
  rw [replaceAt,h₁]
  exact not_or.mpr ⟨hs,fun h => ht (lt_of_lt_of_le h (sum_le_sum_of_subset_of_nonneg
    (Ioc_subset_Ioc_right h₂) (fun _ _ _ => abs_nonneg _)))⟩

end Chain

end
end Manuscript
