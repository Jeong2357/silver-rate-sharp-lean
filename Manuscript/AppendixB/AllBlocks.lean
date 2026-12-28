-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Exceptional
import Manuscript.AppendixB.Reuse

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {C₁ c₁ C A K₀ : ℝ} {E : Finset ℕ}
  {L : ℕ → ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

lemma selectedTurn (hl : 2 ≤ Λ D y) (hp : 0 < Y D y)
    (ha : assembly D y C₁ c₁ A T E L b) (ho : ordinaryFamily D y C₁ c₁ C L)
    (hb : badFamily D y K₀ B) (hj : j ∈ kept D y T i) :
    (selectBlock D y T E L b B i j).turn (prev (kept D y T i) j) j := by
  by_cases hr : replaceAt D y T i j
  · exact (badAt (E:=E) (b:=b) (L:=L) hl hp ha.1 hb hj hr).2.1
  have hs := (not_or.mp hr).1
  rw [pickedOther hr]
  split
  next h =>
    rw [shortPrev hj hs]
    exact (ha.2.2 j h.1).2.2.2.2.2.1
  exact (ho _ _ (shortInput ha.1 hj hs)).2.1

theorem simultaneous : allBlocks := by
  intro C₁ c₁ C A K₀ h₁ h₂ h₃ h₄ h₅ B₀ h₀
  obtain ⟨s,hs,M,hM,h⟩ := blockChoice C₁ c₁ C A K₀ h₁ h₂ h₃ h₄ h₅ B₀ h₀
  refine ⟨max s 2,hs.trans (le_max_left _ _),max M 16,hM.trans (le_max_left _ _),?_⟩
  intro D hd y hy hh L ho B hb T E b ha F
  obtain ⟨hl,hp,_⟩ := sizeLambda hd.2.2.1 hd.2.1
    ((le_max_right _ _).trans hd.2.2.2.2.1.2.1) ((le_max_right _ _).trans hy) hh
  have hc := h D (weakenStd hd (le_max_left _ _)) y ((le_max_left _ _).trans hy) hh
    L ho B hb T E b ha
  apply reuse hd (tag D y T)
  intro σ hσ
  have hu (j : ℕ) (hj : j ∈ kept D y T σ) :=
    (selectedOk hl hp ha ho hb hj).1
  obtain ⟨v,hv,hx,hm,ht⟩ := draw (b:=F σ) hd hσ (R:=kept D y T σ)
    (fun _ hj => keptLe hj)
    (fun j hj => ⟨hu j hj,selectedTurn hl hp ha ho hb hj⟩)
    (fun j hj => ⟨(hc σ hσ j hj).1,(hc σ hσ j hj).2.1⟩)
  refine ⟨v,hv,hx,?_⟩
  intro i hi he
  have hr := keptEq he
  have hf (j : ℕ) (hj : j ∈ kept D y T σ) : F σ j = F i j :=
    ((hc σ hσ j hj).2.2 i (hi.trans hσ) he).2
  have hg := gainTotal (b:=F σ) hd hσ (R:=kept D y T σ) (fun _ hj => keptLe hj)
    hu hx hm ht hi (by rw [hr]; exact Finset.sup_le (fun _ hj => keptLe hj))
  unfold tailSet
  rw [← hr,← hg.2]
  exact ⟨hg.1,congrArg (· + _) (sum_congr rfl fun j hj => by rw [hf j hj])⟩

end Chain

end
end Manuscript
