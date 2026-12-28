-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Picked

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {y C₁ c₁ C A K₀ : ℝ} {i j : ℕ} {T E : Finset ℕ}
  {L : ℕ → ℕ → Block} {b : ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

lemma specialFits (ha : assembly D y C₁ c₁ A T E L b)
    (hi : i ≤ D.n) (hj : j ∈ kept D y T i) (he : j ∈ E)
    (hc : 2 ≤ ((kept D y T i).filter (j < ·)).card)
    (hr : ¬replaceAt D y T i j) :
    let R := kept D y T i
    let u := nxt R D.n j
    fits (prev R j) j u (b j) (selectBlock D y T E L b B i u) := by
  let R := kept D y T i
  let u := nxt R D.n j
  let v := nxt R D.n u
  have hR : ∀ w ∈ R, w ≤ D.n := fun _ h => (keptLe h).trans hi
  obtain ⟨hu,hv⟩ := twoNext hR hj hc
  obtain ⟨hvT,huT,hju,huv,_,_,_,_,hs,hs',_,hf,hg,_⟩ := ha.2.2 j he
  have h₁ : u = nxt T D.n j := nextSame hi hj hu huT hju rfl hs
  have h₂ : v = nxt T D.n u := by
    have hh : nxt R D.n j = nxt T D.n j := h₁
    apply nextSame hi hu hv _ _ rfl <;> rw [hh] <;> assumption
  have h₃ : prev R u = j := prevNxt hj (hR j hj)
  have h₄ : afterEnd D y T i u = v := if_pos hv
  have hr' : ¬replaceAt D y T i u := by
    change ¬(long D y (Ioc (prev R u) u) ∨ long D y (Ioc u (afterEnd D y T i u)))
    rw [h₃,h₄,h₂,h₁]
    exact not_or.mpr ⟨hs,hs'⟩
  change fits (prev R j) j u (b j) (selectBlock D y T E L b B i u)
  have hpre : prev R j = prev T j := shortPrev hj (not_or.mp hr).1
  rw [pickedOther hr',hpre,h₃,h₁]
  split
  next h => exact hg h.1
  next => exact hf

lemma neighborFits (hl : 2 ≤ Λ D y) (hp : 0 < Y D y)
    (ha : assembly D y C₁ c₁ A T E L b) (ho : ordinaryFamily D y C₁ c₁ C L)
    (hb : badFamily D y K₀ B) (hi : i ≤ D.n) (hj : j ∈ kept D y T i)
    (hu : nxt (kept D y T i) D.n j ∈ kept D y T i) :
    let R := kept D y T i
    let u := nxt R D.n j
    fits (prev R j) j u (selectBlock D y T E L b B i j) (selectBlock D y T E L b B i u) := by
  dsimp only
  have hn := selectedOk hl hp ha ho hb hu
  dsimp only at hn
  rw [prevNxt hj ((keptLe hj).trans hi)] at hn
  by_cases hr : replaceAt D y T i j
  · have h' := (badAt (E:=E) (b:=b) (L:=L) hl hp ha.1 hb hj hr).2.2.2.1
    apply h' _ _ hn.1
    unfold nextCap
    dsimp only
    rw [if_pos hu]
    exact hn.2.1
  rw [pickedOther hr]
  split
  next h => exact specialFits ha hi hj h.1 h.2 hr
  next =>
    obtain ⟨hs,hs'⟩ := not_or.mp hr
    have he : afterEnd D y T i j = nxt (kept D y T i) D.n j := if_pos hu
    rw [he] at hs'
    exact (ho _ _ (shortInput ha.1 hj hs)).2.2.2.2 _ _ hn.1 (hn.2.2 hs')

lemma finalFits {B₀ M : ℝ} (hd : D.std B₀ M)
    (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) (hk : Y D y < D.κ)
    (ha : assembly D y C₁ c₁ A T E L b) (ho : ordinaryFamily D y C₁ c₁ C L)
    (hb : badFamily D y K₀ B) (hi : i ≤ D.n) (hj : j ∈ kept D y T i)
    (hu : nxt (kept D y T i) D.n j ∉ kept D y T i) (hji : j < i) :
    fits (prev (kept D y T i) j) j i (selectBlock D y T E L b B i j) (tailBlock D j) := by
  have hn := tailOk hd hji hi
  by_cases hr : replaceAt D y T i j
  · have h' := (badAt (E:=E) (b:=b) (L:=L) hl hp ha.1 hb hj hr).2.2.2.1
    apply h' _ _ hn
    unfold nextCap
    dsimp only
    rw [if_neg hu]
    exact tailAbs hp hk (by rw [tailSet,lastEq hi hj hu])
  rw [pickedOther hr]
  split
  next h => exact (hu (twoNext (D:=D) (fun _ ht => (keptLe ht).trans hi) hj h.2).1).elim
  next =>
    obtain ⟨hs,hs'⟩ := not_or.mp hr
    have he : afterEnd D y T i j = i := if_neg hu
    rw [he] at hs'
    exact (ho _ _ (shortInput ha.1 hj hs)).2.2.2.2 _ _ hn (tailSmall hp hk hl hs')

theorem blockChoice : BlockSelection := by
  intro C₁ c₁ C A K₀ _ _ _ _ _ B₀ _
  refine ⟨2,by norm_num,16,by norm_num,?_⟩
  intro D hd y hy hh L ho B hb T E b ha Lpick i hi j hj
  obtain ⟨hl,hp,hk⟩ := sizeLambda hd.2.2.1 hd.2.1 hd.2.2.2.2.1.2.1 hy hh
  exact ⟨fun hu => neighborFits hl hp ha ho hb hi hj hu,
    fun hu hji => finalFits hd hl hp hk ha ho hb hi hj hu hji,
    fun _ ht he => sameTag hp hi ht hj he E L b B⟩

end
end Manuscript
