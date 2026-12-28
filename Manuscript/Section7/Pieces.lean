-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Spread

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def starts (a : Five) (v : Fin 5) := insert a.u.k (subsets a.u v)
def ends (a : Five) (v : Fin 5) := insert a.u.j (subsets a.u v)
def fromL (a : Five) (D : Data) (y : ℝ) (v : Fin 5) (i : ℕ) :=
  sumPos D i (a.nextV v i)+P D y/6
def fromX (a : Five) (v : Fin 5) (i : ℕ) := a.ξ (a.nextV v i) i

lemma startRange' (h : a.valid D y A) {v : Fin 5} (hi : i ∈ starts a v) :
    i ∈ Ico a.u.k a.u.j := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h.1.1
  rcases mem_insert.mp hi with rfl|hi
  · exact mem_Ico.mpr ⟨le_rfl,by omega⟩
  have hu := mem_Ioo.mp (memPiv h v hi).1
  exact mem_Ico.mpr ⟨hu.1.le,hu.2⟩

lemma maps (h : a.valid D y A) {v : Fin 5} (hi : i ∈ starts a v) :
    a.nextV v i ∈ ends a v ∧ prev (insert a.u.k (ends a v)) (a.nextV v i) = i := by
  have hs := mem_Ico.mp (startRange' h hi)
  have ht (j : ℕ) (hj : j ∈ ends a v) : j ≤ a.u.j := by
    rcases mem_insert.mp hj with rfl|hj
    · exact le_rfl
    exact (mem_Ioo.mp (memPiv h v hj).1).2.le
  refine ⟨nxtMem ht (mem_insert_self _ _) hs.2,?_⟩
  apply prevEq _ (nextMem h v hs.2).1
  · intro j hj hu
    rcases mem_insert.mp hj with rfl|hj
    · exact hs.1
    exact le_of_not_gt (fun he => hu.not_ge (nxtLe hj he))
  rcases mem_insert.mp hi with rfl|hi
  · exact mem_insert_self _ _
  exact mem_insert_of_mem (mem_insert_of_mem hi)

lemma sizeCuts (h : a.valid D y A) (v : Fin 5) :
    a.u.k ∉ subsets a.u v ∧ a.u.j ∉ subsets a.u v ∧
    (starts a v).card = (ends a v).card ∧ (starts a v).card ≤ 4 := by
  have hk : a.u.k ∉ subsets a.u v := fun hm => (lt_irrefl _)
    (mem_Ioo.mp (memPiv h v hm).1).1
  have hj : a.u.j ∉ subsets a.u v := fun hm => (lt_irrefl _)
    (mem_Ioo.mp (memPiv h v hm).1).2
  have hc : (subsets a.u v).card ≤ 3 := (card_le_card (subPiv _ _)).trans
    (by exact card_le_three)
  rw [starts,ends,card_insert_of_notMem hk,card_insert_of_notMem hj]
  exact ⟨hk,hj,rfl,by omega⟩

lemma forwardSum (h : a.valid D y A) (v : Fin 5) (f : ℕ → ℝ) :
    ∑ i ∈ starts a v, f (a.nextV v i) = ∑ i ∈ ends a v, f i := by
  have hin : Set.InjOn (a.nextV v) (starts a v) := by
    intro w hw u hu he
    exact (maps h hw).2.symm.trans ((congrArg _ he).trans (maps h hu).2)
  rw [← sum_image hin]
  have he : (starts a v).image (a.nextV v) = ends a v := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
      exact (maps h hw).1
    rw [card_image_of_injOn hin,(sizeCuts h v).2.2.1]
  rw [he]

lemma lowerPiece (h : fine D y A a) {v : Fin 5} (hi : i ∈ starts a v) :
    X y/12 ≤ sumPos D i (a.nextV v i) := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h.1.1.1.1
  have he := subPiv a.u v
  have ht := (nextMem h.1.1 v (mem_Ico.mp (startRange' h.1.1 hi)).2)
  have hu : ∃ w ≤ a.nextV v i, (i,w) ∈ a.u.intervals := by
    have hh : i = a.u.k ∨ i ∈ ({a.u.a,a.u.b,a.u.c} : Finset ℕ) :=
      (mem_insert.mp hi).imp_right (fun hm => he hm)
    have hv := ht.2.2
    simp at hh hv
    rcases hh with rfl|rfl|rfl|rfl
    · exact ⟨a.u.a,by omega,by simp [Split.intervals]⟩
    · exact ⟨a.u.b,by omega,by simp [Split.intervals]⟩
    · exact ⟨a.u.c,by omega,by simp [Split.intervals]⟩
    exact ⟨a.u.j,by omega,by simp [Split.intervals]⟩
  obtain ⟨w,hw,hm⟩ := hu
  have hs := (abs_le.mp (h.1.2.1.2.2.1 (i,w) hm).1).1
  have h₁ := (pivotCost h.1 (i:=a.u.b) (by simp)).1
  have hx : 0 < X y := exp_pos _
  apply le_trans _ (show sumPos D i w ≤ sumPos D i (a.nextV v i) from
    sum_le_sum_of_subset_of_nonneg (Ioo_subset_Ioo_right hw) (fun _ _ _ => le_max_right _ _))
  change - (20*d y*D.b a.u.b) ≤ sumPos D i w-D.b a.u.b at hs
  nlinarith [(errors h).2.1]

end SeqFive

end
end Manuscript
