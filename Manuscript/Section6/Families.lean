-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Exceptional

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {y : ℝ} {T : Finset ℕ} {i j : ℕ}

def intervals (D : Data) (y : ℝ) (T : Finset ℕ) (i : ℕ) :=
  let R := kept D y T i
  let S := (R.filter fun j => long D y (Ioc (prev R j) j)).image (fun j => (prev R j,j))
  if long D y (tailSet D y T i) then insert (R.sup id,i) S else S

def bigSteps (D : Data) (y : ℝ) (i : ℕ) :=
  ((Icc 1 i).filter fun j => Y D y < D.b j).image (fun j => (j-1,j))

lemma intervalMem {a : ℕ × ℕ} :
    a ∈ intervals D y T i ↔
    long D y (Ioc a.1 a.2) ∧ ((a.2 ∈ kept D y T i ∧ a.1 = prev (kept D y T i) a.2)
      ∨ a = ((kept D y T i).sup id,i)) := by
  rcases a with ⟨u,v⟩
  unfold intervals tailSet
  dsimp
  split <;> simp only [mem_insert, mem_image, mem_filter, Prod.mk.injEq] <;>
    constructor <;> intro h
  · rcases h with ⟨rfl,rfl⟩|⟨j,⟨hm,hl⟩,rfl,rfl⟩
    · exact ⟨by assumption,Or.inr ⟨rfl,rfl⟩⟩
    · exact ⟨hl,Or.inl ⟨hm,rfl⟩⟩
  · rcases h with ⟨hl,⟨hm,rfl⟩|h⟩
    · exact Or.inr ⟨_,⟨hm,hl⟩,rfl,rfl⟩
    · exact Or.inl h
  · obtain ⟨j,⟨hm,hl⟩,rfl,rfl⟩ := h
    exact ⟨hl,Or.inl ⟨hm,rfl⟩⟩
  · rcases h with ⟨hl,⟨hm,rfl⟩|⟨rfl,rfl⟩⟩
    · exact ⟨_,⟨hm,hl⟩,rfl,rfl⟩
    · contradiction

lemma longLt (hY : 0 < Y D y) {u v : ℕ} (h : long D y (Ioc u v)) : u < v := by
  by_contra! hn
  unfold long at h
  rw [Ioc_eq_empty_of_le hn,sum_empty] at h
  exact hY.not_ge h.le

lemma intervalsCard (hY : 0 < Y D y) :
    (intervals D y T i).card =
    ((kept D y T i).filter fun j => long D y (Ioc (prev (kept D y T i) j) j)).card +
      (if long D y (tailSet D y T i) then 1 else 0) := by
  unfold intervals
  dsimp
  split
  · rename_i h
    rw [card_insert_of_notMem,card_image_of_injOn (by intro x _ z _ e; exact congrArg Prod.snd e)]
    intro ha
    obtain ⟨j,hj,he⟩ := mem_image.mp ha
    have hji : j = i := congrArg Prod.snd he
    subst j
    exact (longLt hY h).not_ge (le_sup (f:=id) (mem_filter.mp hj).1)
  · rw [card_image_of_injOn (by intro x _ z _ e; exact congrArg Prod.snd e),add_zero]

lemma intervalsDisj {a b : ℕ × ℕ}
    (ha : a ∈ intervals D y T i) (hb : b ∈ intervals D y T i) (hn : a ≠ b) :
    Disjoint (Ioc a.1 a.2) (Ioc b.1 b.2) := by
  have H (u v : ℕ × ℕ) (h : u.2 ≤ v.1) : Disjoint (Ioc u.1 u.2) (Ioc v.1 v.2) :=
    disjoint_left.mpr fun _ hx hy => (mem_Ioc.mp hy).1.not_ge ((mem_Ioc.mp hx).2.trans h)
  obtain ⟨_,⟨h₁,e₁⟩|rfl⟩ := intervalMem.mp ha <;>
    obtain ⟨_,⟨h₂,e₂⟩|rfl⟩ := intervalMem.mp hb
  · rcases lt_trichotomy a.2 b.2 with h|h|h
    · exact H a b ((lePrev h₁ h).trans_eq e₂.symm)
    · exact (hn (Prod.ext (e₁.trans ((congrArg _ h).trans e₂.symm)) h)).elim
    · exact (H b a ((lePrev h₂ h).trans_eq e₁.symm)).symm
  · exact H _ _ (le_sup (f:=id) h₁)
  · exact (H b (_,i) (le_sup (f:=id) h₂)).symm
  · exact (hn rfl).elim

end
end Manuscript
