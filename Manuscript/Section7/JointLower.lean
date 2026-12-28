-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.IntegralThree

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

theorem lowerFrom (h₁ : ThresholdFloor) (h₂ : ThreeThresholds) : JointLowerBound := by
  intro B hB
  obtain ⟨C,hc,s₁,_,m₁,_,hf⟩ := h₁ B hB
  obtain ⟨K,hk,s₂,_,m₂,_,hg⟩ := h₂ B hB
  obtain ⟨L,hl,q,hq,s₃,_,hu⟩ := few B hB
  refine ⟨K*(L+95)+1180*C,by positivity,min q (1/200),by positivity,
    max 8 (max s₁ (max s₂ s₃)),by simp,?_⟩
  intro s hs
  simp only [max_le_iff] at hs
  obtain ⟨m₃,_,h₃⟩ := hu s hs.2.2.2
  obtain ⟨m₄,hm,h₄⟩ := setup B (show 1 ≤ s by linarith [hs.1])
  refine ⟨max (max m₁ m₂) (max m₃ m₄),hm.trans ((le_max_right ..).trans (le_max_right ..)),?_⟩
  intro D hd t ht
  have h (m : ℝ) (hh : m = m₁ ∨ m = m₂ ∨ m = m₃ ∨ m = m₄) : D.std B m := by
    apply weakenStd hd;grind
  exact jointEstimate hd (h₄ D (h _ (by simp)) t ht) hs.1 ht hc hk hl hq
    (fun y hy => hf D (h _ (by simp)) y (hs.2.1.trans hy))
    (fun y hy => hg D (h _ (by simp)) t ht y ⟨hs.2.2.1.trans hy.1,hy.2⟩)
    (h₃ D (h _ (by simp)) t ht)

end Few

end
end Manuscript
