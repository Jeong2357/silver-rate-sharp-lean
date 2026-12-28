-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.RunSize

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Runs
variable {D : Data} {y : ℝ} {l i j : ℕ}
def notGood (D : Data) (y : ℝ) (i : ℕ) :=
  ((cuts D y).filter fun j => ¬good D y j).filter (· ≤ i)

lemma lastOrNext (hj : j ∈ cuts D y) (hi : j ≤ i) :
    prev (cuts D y) (i+1) = j ∨
    nxt (cuts D y) D.n j ∈ cuts D y ∧ nxt (cuts D y) D.n j ≤ i := by
  by_cases h : ∃ u ∈ cuts D y, j < u ∧ u ≤ i
  · obtain ⟨u,hu,h₁,h₂⟩ := h
    exact Or.inr ⟨nxtMem (fun _ hm => (mem_Icc.mp (mem_filter.mp hm).1).2) hu h₁,
      (nxtLe hu h₁).trans h₂⟩
  exact Or.inl (prevEq hj (by omega) (fun u hu ht =>
    le_of_not_gt (fun hh => h ⟨u,hu,hh,by omega⟩)))

lemma outsideBound (D : Data) (y : ℝ) (i : ℕ) :
    (outside D y i).card ≤ 3*((notGood D y i).card+1) := by
  let R := cuts D y
  let F := insert (i+1) (notGood D y i)
  let p := prev R
  have hs : outside D y i ⊆ F ∪ F.image p ∪ F.image (p ∘ p) := by
    intro j hj
    obtain ⟨hh,hi⟩ := mem_filter.mp hj
    obtain ⟨hc,hn⟩ := mem_sdiff.mp hh
    have hE (u : ℕ) (hu : u ∈ R) (ht : u ≤ i) (hg : ¬good D y u) : u ∈ F :=
      mem_insert_of_mem (mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hg⟩,ht⟩)
    have hp (u : ℕ) (hu : u ∈ R) : p (nxt R D.n u) = u :=
      prevNxt hu (mem_Icc.mp (mem_filter.mp hu).1).2
    by_cases hg : good D y j
    · rcases lastOrNext hc hi with h|⟨hu,hui⟩
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,mem_insert_self _ _,h⟩))
      by_cases h₁ : good D y (nxt R D.n j)
      · apply mem_union_right
        rcases lastOrNext hu hui with h|⟨hv,hvi⟩
        · exact mem_image.mpr ⟨i+1,mem_insert_self _ _,(congrArg p h).trans (hp j hc)⟩
        have h₂ : ¬good D y (nxt R D.n (nxt R D.n j)) := fun h =>
          hn (mem_filter.mpr ⟨hc,hg,h₁,h⟩)
        exact mem_image.mpr ⟨_,hE _ hv hvi h₂,(congrArg p (hp _ hu)).trans (hp j hc)⟩
      exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨_,hE _ hu hui h₁,hp j hc⟩))
    exact mem_union_left _ (mem_union_left _ (hE _ hc hi hg))
  have ht := (card_le_card hs).trans (card_union_le _ _)
  have h₁ := card_union_le F (F.image p)
  have h₂ : F.card ≤ (notGood D y i).card+1 := card_insert_le _ _
  have h₃ : (F.image p).card ≤ F.card := card_image_le
  have h₄ : (F.image (p ∘ p)).card ≤ F.card := card_image_le
  omega

def missA (D : Data) (y : ℝ) (i : ℕ) :=
  ((cuts D y).filter (fun j => ¬preGood D y j)).filter (· ≤ i)
def missB (D : Data) (y : ℝ) (i : ℕ) :=
  ((cuts D y).filter (fun j => preGood D y j ∧ ¬good D y j)).filter (· ≤ i)

lemma partCount (D : Data) (y : ℝ) {l : ℕ} (hl : l ≤ 2) (i : ℕ) :
    (part D y l i).card ≤ 260*(1+(missA D y i).card+(irregular D y i).card+(missB D y i).card) := by
  have ht := freeCount D y hl i
  have he : part D y l i ⊆ free D y l i ∪ stops D y i := by
    intro a ha
    by_cases h : a ∈ stops D y i
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
  have h₁ := (card_le_card he).trans (card_union_le _ _)
  have h₂ : (stops D y i).card ≤ (outside D y i).card + (irregular D y i).card := card_union_le _ _
  have h₃ := outsideBound D y i
  have h₄ : notGood D y i ⊆ missA D y i ∪ missB D y i := by
    intro a ha
    obtain ⟨h,hi⟩ := mem_filter.mp ha
    obtain ⟨hc,hg⟩ := mem_filter.mp h
    by_cases hn : preGood D y a
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hc,hn,hg⟩,hi⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hc,hn⟩,hi⟩)
  have h₅ := (card_le_card h₄).trans (card_union_le _ _)
  omega

theorem remaining : RemainingCuts := by
  refine ⟨260,by norm_num,?_⟩
  intro B _
  refine ⟨1,le_rfl,1,le_rfl,?_⟩
  intro D hd _ _ y _ l hl
  have hw := hd.2.2.2.2.2.1.1
  have h₁ : (∑ i, D.w i * ((part D y l i.val).card:ℝ)) ≤
      ∑ i, D.w i * (260*(1+((missA D y i.val).card:ℝ)+(irregular D y i.val).card+
        (missB D y i.val).card)) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw.1 i)
    exact_mod_cast partCount D y hl i.val
  simp only [mul_add,mul_one,sum_add_distrib,← mul_assoc, mul_right_comm (D.w _) (260:ℝ),
    ← sum_mul,hw.2] at h₁
  unfold missed missedNeg ecount Data.avg expectation
  unfold part missA missB irregular at h₁
  linarith
end Runs

end
end Manuscript
