-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Tail

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {y C₁ c₁ C A K₀ : ℝ} {i j u : ℕ} {T E : Finset ℕ}
  {L : ℕ → ℕ → Block} {b : ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

def afterEnd (D : Data) (y : ℝ) (T : Finset ℕ) (i j : ℕ) :=
  let R := kept D y T i
  let u := nxt R D.n j
  if u ∈ R then u else i
def cap (D : Data) (y : ℝ) (u v : ℕ) := (Λ D y*exp (mu D y (Ioc u v)))^6
def nextCap (D : Data) (y : ℝ) (T : Finset ℕ) (i j : ℕ) :=
  let R := kept D y T i
  let u := nxt R D.n j
  if u ∈ R then cap D y j u else exp (chargeIndex D y T i+2)
def replaceAt (D : Data) (y : ℝ) (T : Finset ℕ) (i j : ℕ) :=
  long D y (Ioc (prev (kept D y T i) j) j) ∨ long D y (Ioc j (afterEnd D y T i j))

lemma nextCapGe (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) :
    1 ≤ nextCap D y T i j := by
  unfold nextCap
  dsimp only
  split
  · exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by linarith)
      (one_le_exp (muNonneg hp _)))
  exact one_le_exp (by positivity)

lemma pickedBad (h : replaceAt D y T i j) :
    selectBlock D y T E L b B i j = B (prev (kept D y T i) j) j (nextCap D y T i j) := by
  unfold selectBlock
  dsimp only
  unfold replaceAt afterEnd at h
  dsimp only at h
  rw [if_pos h]
  unfold nextCap cap
  dsimp only
  split <;> simp_all only [if_true,if_false]

lemma pickedOther (h : ¬replaceAt D y T i j) :
    selectBlock D y T E L b B i j =
      if j ∈ E ∧ 2 ≤ ((kept D y T i).filter (j < ·)).card then b j else L (prev (kept D y T i) j) j := by
  unfold selectBlock
  dsimp only
  unfold replaceAt afterEnd at h
  dsimp only at h
  rw [if_neg h]

lemma nextSame (hi : i ≤ D.n) (hj : j ∈ kept D y T i)
    (hn : nxt (kept D y T i) D.n j ∈ kept D y T i)
    (hu : u ∈ T) (hju : j < u) (he : u = nxt T D.n j)
    (hs : ¬long D y (Ioc j u)) : nxt (kept D y T i) D.n j = u := by
  have hjn := (keptLe hj).trans hi
  have h₁ : u ≤ nxt (kept D y T i) D.n j := he.le.trans
    (nxtLe (keptSub _ _ _ _ hn) (nxtGt _ hjn))
  have h₂ := (le_abs_self _).trans (shortBound hs (mem_Ioc.mpr ⟨hju,le_rfl⟩))
  exact le_antisymm (nxtLe (mem_filter.mpr ⟨hu,h₁.trans (keptLe hn),h₂⟩) hju) h₁

lemma twoNext {R : Finset ℕ} (hn : ∀ v ∈ R, v ≤ D.n) (hj : j ∈ R)
    (hc : 2 ≤ (R.filter (j < ·)).card) :
    nxt R D.n j ∈ R ∧ nxt R D.n (nxt R D.n j) ∈ R := by
  obtain ⟨v,hv,w,hw,hne⟩ := one_lt_card.mp hc
  obtain ⟨hv,hjv⟩ := mem_filter.mp hv
  obtain ⟨hw,hjw⟩ := mem_filter.mp hw
  have hu := nxtMem hn hv hjv
  have h₁ := nxtLe (n:=D.n) hv hjv
  have h₂ := nxtLe (n:=D.n) hw hjw
  refine ⟨hu,?_⟩
  rcases lt_or_gt_of_ne hne with h|h
  · exact nxtMem hn hw (h₁.trans_lt h)
  exact nxtMem hn hv (h₂.trans_lt h)

lemma smallAbs {k : ℕ} {a : Block} (hl : 2 ≤ Λ D y) (hp : 0 < Y D y)
    (hs : a.small D y k j) : a.absolute D y (cap D y k j) k j := by
  have ht : Λ D y ^ 6 ≤ cap D y k j := pow_le_pow_left₀ (by linarith)
    (le_mul_of_one_le_right (by linarith) (one_le_exp (muNonneg hp _))) _
  intro v hv
  obtain ⟨hz,hg⟩ := hs v hv
  rw [abs_of_nonneg hz.1,abs_of_nonneg hg.1]
  exact ⟨hz.2.trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)),
    hg.2.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht (sq_nonneg _)) hp.le)⟩

def ordinaryFamily (D : Data) (y C₁ c₁ C : ℝ) (L : ℕ → ℕ → Block) :=
  ∀ k j, ordinaryInput D y k j → ordinary D y C₁ c₁ C k j (L k j)
def badFamily (D : Data) (y K₀ : ℝ) (B : ℕ → ℕ → ℝ → Block) :=
  ∀ k j, k < j → j ≤ D.n → X y/rho^2 < D.b j → D.b j ≤ Y D y →
    ∀ a ≥ 1, bad D y K₀ a k j (B k j a)

lemma badAt (hl : 2 ≤ Λ D y) (hp : 0 < Y D y)
    (ht : admissibleT D y T) (hb : badFamily D y K₀ B)
    (hj : j ∈ kept D y T i) (hr : replaceAt D y T i j) :
    bad D y K₀ (nextCap D y T i j) (prev (kept D y T i) j) j (selectBlock D y T E L b B i j) := by
  obtain ⟨hm,hsize⟩ := mem_filter.mp (ht.2 (keptSub _ _ _ _ hj))
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hm
  rw [pickedBad hr]
  exact hb _ _ (prevLt _ h₁) h₂ hsize (keptY hj) _ (nextCapGe hl hp)

lemma selectedOk (hl : 2 ≤ Λ D y) (hp : 0 < Y D y)
    (ha : assembly D y C₁ c₁ A T E L b) (ho : ordinaryFamily D y C₁ c₁ C L)
    (hb : badFamily D y K₀ B) (hj : j ∈ kept D y T i) :
    let k := prev (kept D y T i) j
    let a := selectBlock D y T E L b B i j
    a.ok D k j ∧ a.absolute D y (cap D y k j) k j ∧
      (¬long D y (Ioc k j) → a.small D y k j) := by
  dsimp only
  by_cases hr : replaceAt D y T i j
  · have ht := badAt (E:=E) (b:=b) (L:=L) hl hp ha.1 hb hj hr
    exact ⟨ht.1,ht.2.2.2.2⟩
  have hs := (not_or.mp hr).1
  rw [pickedOther hr]
  split
  next h =>
    rw [shortPrev hj hs]
    obtain ⟨_,_,_,_,h₁,_,h₂,_⟩ := ha.2.2 j h.1
    exact ⟨h₁,smallAbs hl hp h₂,fun _ => h₂⟩
  next =>
    obtain ⟨h₁,_,h₂,_⟩ := ho _ _ (shortInput ha.1 hj hs)
    exact ⟨h₁,smallAbs hl hp h₂,fun _ => h₂⟩

end
end Manuscript
