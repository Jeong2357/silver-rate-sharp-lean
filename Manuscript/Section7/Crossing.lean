-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.PartitionSum

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

lemma crossing {a : Five} (hf : fine D y A a) (hl : l ≤ 2) (hi : i ≤ D.n) :
    ∑ v ∈ (chunk D y l a.u.j).filter (· ≤ i), summand D y l v ≤
      (if a.u.j ≤ i then theta D y a.u (row l) else 0) +
      (if a.u.j = nxt (cuts D y) D.n i then 36 else 0) := by
  have hp := hf.1.1.1.1
  by_cases h : a.u.j ≤ i
  · rw [if_pos h,filter_true_of_mem (fun w (hw : w ∈ chunk D y l a.u.j) => (mem_Ioc.mp (mem_filter.mp hw).2).2.trans h),
      chunkSum hp hl]
    split <;> linarith
  rw [if_neg h,zero_add]
  by_cases hc : a.u.j = nxt (cuts D y) D.n i
  · rw [if_pos hc]
    let S := (chunk D y l a.u.j).filter (· ≤ i)
    have hh : S ⊆ subsets a.u (row l) := by
      intro v hv
      obtain ⟨hv,hvi⟩ := mem_filter.mp hv
      rw [chunkEq hp hl] at hv
      exact mem_of_mem_insert_of_ne hv (by omega)
    have hS : (S.card:ℝ) ≤ 3 := by
      exact_mod_cast (card_le_card (hh.trans (subPiv ..))).trans card_le_three
    apply le_trans (b := ∑ _v ∈ S, (12:ℝ))
    · exact sum_le_sum fun v hv => chunkPartial hf hl (mem_filter.mp hv).1
        ((mem_filter.mp hv).2.trans_lt (lt_of_not_ge h))
    rw [sum_const,nsmul_eq_mul]
    linarith
  rw [if_neg hc,filter_false_of_mem,sum_empty]
  intro v hv hvi
  have hu := (mem_Ioc.mp (mem_filter.mp hv).2).1
  have hl' := nxtLe (n:=D.n) hp.2.1 (lt_of_not_ge h)
  have hm := nxtMem (fun w hw => (mem_Icc.mp (mem_filter.mp hw).1).2) hp.2.1 (lt_of_not_ge h)
    (n:=D.n)
  have he := lePrev hm (lt_of_le_of_ne hl' (Ne.symm hc))
  have := nxtGt (cuts D y) hi
  exact this.not_ge (he.trans (hu.le.trans hvi))

def special (D : Data) (y : ℝ) (w : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ (better D y).filter (· ≤ i), w j
def simple (D : Data) (y C₁ c₁ : ℝ) (l i : ℕ) :=
  ∑ j ∈ (outside D y l).filter (· ≤ i), tau D y C₁ c₁ (prev (partitionCuts D y l) j) j
def θ (D : Data) (y : ℝ) (a : ℕ → Five) (l : ℕ) (j : ℕ) := theta D y (a j).u (row l)
def μ (D : Data) (y : ℝ) (a : ℕ → Five) (j : ℕ) := mean (theta D y (a j).u)

lemma truncated {a : ℕ → Five} (hf : ∀ j ∈ better D y, fine D y A (a j) ∧ (a j).u.j = j)
    (hl : l ≤ 2) (hi : i ≤ D.n) :
    ∑ j ∈ better D y, ∑ v ∈ (chunk D y l j).filter (· ≤ i), summand D y l v ≤
    special D y (θ D y a l) i+36 := by
  have hh : ∀ j ∈ better D y,
      ∑ v ∈ (chunk D y l j).filter (· ≤ i), summand D y l v ≤
      (if j ≤ i then θ D y a l j else 0)+(if j = nxt (cuts D y) D.n i then 36 else 0) := by
    intro j hj
    have h := crossing (hf j hj).1 hl hi
    rw [(hf j hj).2] at h
    exact h
  apply le_trans (sum_le_sum hh)
  rw [sum_add_distrib,← sum_filter,special,sum_ite_eq']
  split <;> linarith

lemma separateCost (hl : l ≤ 2) (D : Data) (y C₁ c₁ : ℝ) (w : ℕ → ℝ) (i : ℕ) :
    ∑ j ∈ (partitionCuts D y l).filter (· ≤ i),
      (if j ∈ better D y then w j else tau D y C₁ c₁ (prev (partitionCuts D y l) j) j) =
    special D y w i + simple D y C₁ c₁ l i := by
  have he : ((partitionCuts D y l).filter (· ≤ i)).filter (· ∈ better D y) =
      (better D y).filter (· ≤ i) := by
    ext j
    simp only [mem_filter]
    exact ⟨fun q => ⟨q.2,q.1.2⟩,fun q => ⟨⟨(partAdmit D y hl).1 (mem_filter.mp q.1).1,q.2⟩,q.1⟩⟩
  have he' : ((partitionCuts D y l).filter (· ≤ i)).filter (· ∉ better D y) =
      (outside D y l).filter (· ≤ i) := by
    ext j
    simp only [outside,mem_filter,mem_sdiff]
    tauto
  rw [sum_ite,he,he']; rfl

end Level

end
end Manuscript
