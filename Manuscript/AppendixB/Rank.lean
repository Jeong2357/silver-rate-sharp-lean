-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Choice

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

def site (R : Finset ℕ) (σ : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if hi : i < R.card then R.orderEmbOfFin rfl ⟨i,hi⟩ else σ

lemma start (R : Finset ℕ) (σ : ℕ) : site R σ 0 = 0 := rfl

lemma rankMem (σ : ℕ) (hi : i < R.card) : site R σ (i+1) ∈ R := by
  rw [site,dif_pos hi]
  exact orderEmbOfFin_mem .. 

lemma findRank (σ : ℕ) (hj : j ∈ R) : ∃ i < R.card, site R σ (i+1) = j := by
  obtain ⟨i,hi⟩ := (show j ∈ Set.range (R.orderEmbOfFin rfl) by
    rw [range_orderEmbOfFin];exact hj)
  exact ⟨i.val,i.isLt,by rw [site,dif_pos i.isLt];exact hi⟩

lemma rankLt (σ : ℕ) (ha : a < R.card) (hi : i < R.card) :
    site R σ (a+1) < site R σ (i+1) ↔ a < i := by
  rw [site,site,dif_pos ha,dif_pos hi,OrderEmbedding.lt_iff_lt]
  rfl

lemma rankPrev (σ : ℕ) (hi : i < R.card) : prev R (site R σ (i+1)) = site R σ i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    obtain ⟨hm,ht⟩ := mem_filter.mp hj
    obtain ⟨a,ha,rfl⟩ := findRank σ hm
    have hh := (rankLt σ ha hi).mp ht
    cases i with
    | zero => omega
    | succ i =>
      exact le_of_not_gt (fun h => (Nat.not_lt_of_ge (Nat.le_of_lt_succ hh))
        ((rankLt σ (by omega : i < R.card) ha).mp h))
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    have h : i < R.card := by omega
    exact lePrev (rankMem σ h) ((rankLt σ h hi).mpr (by omega))

lemma rankEnd (R : Finset ℕ) (σ : ℕ) : site R σ R.card = R.sup id := by
  have h (n : ℕ) (hn : n = R.card) : site R σ n = R.sup id := by
    cases n with
    | zero => simp [start,card_eq_zero.mp hn.symm]
    | succ n =>
      have hi : n < R.card := by omega
      apply le_antisymm (le_sup (f:=id) (rankMem σ hi))
      apply Finset.sup_le
      intro j hj
      obtain ⟨a,ha,rfl⟩ := findRank σ hj
      exact le_of_not_gt fun h => (by have := (rankLt σ hi ha).mp h;omega)
  exact h _ rfl

lemma rankNext (hR : ∀ j ∈ R, j ≤ D.n) (σ : ℕ) (hi : i+1 < R.card) :
    nxt R D.n (site R σ (i+1)) = site R σ (i+2) := by
  have hh : i < R.card := by omega
  have hm := rankMem σ hi
  have ht := (rankLt σ hh hi).mpr (by omega)
  apply le_antisymm (nxtLe hm ht)
  obtain ⟨a,ha,he⟩ := findRank σ (nxtMem hR hm ht)
  have hl := nxtGt R (hR _ (rankMem σ hh))
  rw [← he] at hl ⊢
  have hu := (rankLt σ hh ha).mp hl
  exact le_of_not_gt fun h => (by have := (rankLt σ ha hi).mp h;omega)

lemma sumDiff (R : Finset ℕ) (σ : ℕ) (f : ℕ → ℝ) :
    ∑ j ∈ R, (f j-f (prev R j)) = f (R.sup id)-f 0 := by
  rw [← rankEnd R σ,← start R σ]
  refine Eq.trans ?_ (sum_range_sub (fun i => f (site R σ i)) R.card)
  symm
  apply sum_bij (fun i _ => site R σ (i+1))
  · exact fun _ hi => rankMem _ (mem_range.mp hi)
  · intro i hi a ha he
    have h := rankLt σ (mem_range.mp hi) (mem_range.mp ha)
    have h' := rankLt σ (mem_range.mp ha) (mem_range.mp hi)
    rw [he] at h h'
    omega
  · intro j hj
    obtain ⟨i,hi,he⟩ := findRank σ hj
    exact ⟨i,mem_range.mpr hi,he⟩
  intro i hi
  rw [rankPrev σ (mem_range.mp hi)]

end Chain

end
end Manuscript
