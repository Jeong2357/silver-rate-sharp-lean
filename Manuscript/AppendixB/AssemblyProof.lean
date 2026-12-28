-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.BadBlock
import Manuscript.AppendixB.Rare
import Manuscript.AppendixB.AvgCost

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

theorem assembleEstimate : AssemblyBound := by
  intro C₁ c₁ C A hc hc' hC hA B₀ h₀
  obtain ⟨K₀,hk,hbad⟩ := Join.badBlock
  obtain ⟨s₁,_,m₁,_,h₁⟩ := hbad B₀ h₀
  obtain ⟨s₂,_,m₂,_,h₂⟩ := simultaneous C₁ c₁ C A K₀ hc hc' hC hA hk B₀ h₀
  obtain ⟨J,hJ,s₃,_,m₃,_,h₃⟩ := rareEstimate B₀ h₀
  obtain ⟨Q,hQ,h₄'⟩ := lambdaError
  obtain ⟨s₄,_,m₄,_,h₄⟩ := h₄' B₀ h₀
  have hn : 0 < bound C c₁ K₀ A J Q := by unfold bound totalCost K rateCost;positivity
  refine ⟨_,hn,max 2 (max (max s₁ s₂) (max s₃ s₄)),by simp,
    max 16 (max (max m₁ m₂) (max m₃ m₄)),by simp,?_⟩
  intro D hd y hy hh L ho T E b ha
  simp only [max_le_iff] at hy
  obtain ⟨hl,hp,_⟩ := sizeLambda hd.2.2.1 hd.2.1
    ((le_max_left _ _).trans hd.2.2.2.2.1.2.1) hy.1 hh
  have hm : ∀ m, m = m₁ ∨ m = m₂ ∨ m = m₃ ∨ m = m₄ → D.std B₀ m := by
    intro m h; apply weakenStd hd; grind
  have h₅ := h₁ D (hm _ (by simp)) y hy.2.1.1 hh
  letI : Nonempty Block := ⟨tailBlock D 0⟩
  choose! B hb using h₅
  have hv := h₂ D (hm _ (by simp)) y hy.2.1.2 hh L ho B hb T E b ha
  have he := h₃ D (hm _ (by simp)) y hy.2.2.1 hh T ha.1
  have hu := h₄ D (hm _ (by simp)) y hy.2.2.2 hh
  exact avgCost hd hy.1 hh hl hp hc hc' hk hC hA ha ho hb he hu hv

end Chain

end
end Manuscript
