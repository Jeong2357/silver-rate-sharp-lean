-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.OneLevel

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

def row : ℕ → Fin 5
  | 0 => 0
  | 1 => 1
  | _ => 4
def chunk (D : Data) (y : ℝ) (l j : ℕ) :=
  (level D y l).filter (· ∈ Ioc (prev (cuts D y) j) j)
def summand (D : Data) (y : ℝ) (l v : ℕ) := term D y (prev (level D y l) v) v

lemma chunkEq {u : Split} (h : u.pivots D y) (hl : l ≤ 2) :
    chunk D y l u.j = insert u.j (subsets u (row l)) := by
  obtain ⟨he,hj,ha,hb,hc,hd,h₁,h₂⟩ := h
  have hx := (mem_Icc.mp (mem_filter.mp hj).1).2
  have hh : chunk D y l u.j =
      insert u.j ((Ioo u.k u.j).filter fun i => X y/rho^l < D.b i) := by
    ext i
    by_cases hi : i = u.j
    · subst i
      exact iff_of_true (mem_filter.mpr ⟨inLevel hj l,mem_Ioc.mpr ⟨by omega,le_rfl⟩⟩)
        (mem_insert_self ..)
    simp only [chunk,level,mem_filter,mem_Icc,mem_Ioc,mem_insert,mem_Ioo]
    grind
  rw [hh]
  interval_cases l
  · have h₀ : (Ioo u.k u.j).filter (fun i => X y/rho^0 < D.b i) = ∅ := by
      apply filter_false_of_mem
      intro i hi
      simpa using Geometry.inside hj he i hi
    rw [h₀];rfl
  · rw [pow_one,h₁];rfl
  · rw [h₂];rfl

lemma chunkPrev (hj : j ∈ cuts D y) (hi : i ∈ chunk D y l j) :
    prev (level D y l) i = prev (insert (prev (cuts D y) j) (chunk D y l j)) i := by
  obtain ⟨_,ht⟩ := mem_filter.mp hi
  obtain ⟨hk,hh⟩ := mem_Ioc.mp ht
  apply le_antisymm <;> apply Finset.sup_le
  · intro v hv
    obtain ⟨hv,hvi⟩ := mem_filter.mp hv
    rcases le_or_gt v (prev (cuts D y) j) with h|h
    · exact h.trans (lePrev (mem_insert_self ..) hk)
    exact lePrev (mem_insert_of_mem (mem_filter.mpr ⟨hv,mem_Ioc.mpr ⟨h,hvi.le.trans hh⟩⟩)) hvi
  intro v hv
  obtain ⟨hv,hvi⟩ := mem_filter.mp hv
  rcases mem_insert.mp hv with rfl|hv
  · by_cases h : prev (cuts D y) j = 0
    · exact h.le.trans (Nat.zero_le _)
    exact lePrev (inLevel (Geometry.cutMember hj rfl h) l) hvi
  exact lePrev (mem_filter.mp hv).1 hvi

lemma chunkSum {u : Split} (h : u.pivots D y) (hl : l ≤ 2) :
    ∑ i ∈ chunk D y l u.j, summand D y l i = theta D y u (row l) := by
  unfold theta
  dsimp only
  rw [← chunkEq h hl,h.1]
  exact sum_congr rfl fun i hi => congrArg (fun v => term D y v i) (chunkPrev h.2.1 hi)

lemma chunkPartial {a : Five} (h : fine D y A a) (hl : l ≤ 2)
    (hi : i ∈ chunk D y l a.u.j) (ht : i < a.u.j) : summand D y l i ≤ 12 := by
  have hv := h.1.1
  have hc := chunkEq hv.1.1 hl
  change chunk D y l a.u.j = ends a (row l) at hc
  have he : i ∈ ends a (row l) := hc ▸ hi
  have hp := (pivotCost h.1 (subPiv a.u _ (mem_of_mem_insert_of_ne he ht.ne)))
  have hs : ∃ w ∈ starts a (row l), a.nextV (row l) w = i := by
    have hin : Set.InjOn (a.nextV (row l)) (starts a (row l)) := by
      intro w hw u hu eq
      exact (maps hv hw).2.symm.trans ((congrArg _ eq).trans (maps hv hu).2)
    have him : (starts a (row l)).image (a.nextV (row l)) = ends a (row l) := by
      apply eq_of_subset_of_card_le
      · intro j hj
        obtain ⟨v,hv',rfl⟩ := mem_image.mp hj
        exact (maps hv hv').1
      rw [card_image_of_injOn hin,(sizeCuts hv _).2.2.1]
    exact mem_image.mp (him.symm ▸ he)
  obtain ⟨w,hw,rfl⟩ := hs
  have hx : 0 < X y := exp_pos _
  have hm := lowerPiece h hw
  have hz := h.1.2.2.2.2.1
  rw [summand,chunkPrev hv.1.1.2.1 hi,← hv.1.1.1,hc,(maps hv hw).2,term]
  apply (log_le_sub_one_of_pos (div_pos (by linarith [hp.1]) (by linarith))).trans
  rw [sub_le_iff_le_add,div_le_iff₀ (by linarith)]
  linarith [hp.2.1]

end Level

end
end Manuscript
