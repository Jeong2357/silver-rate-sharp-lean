-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.SmallRate
import Manuscript.Section3.ScaleTrial

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma rateBeta (counting : CountBound) {β k : ℝ} (hb : 0 < β) (hb' : β < 1) (hk : 1 < k) :
    ∃ c > 0, ∀ κ ≥ k, ∀ L > 0, ∀ ε > 0, ε ≤ β →
    ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
    guarantee κ L ε h true → c*κ^r*log (1/ε) ≤ (n:ℝ) := by
  obtain ⟨B,hB,hb₁⟩ := largeRate counting hb hb'
  obtain ⟨C,hC,hc⟩ := smallRate hk
  refine ⟨(max B C)⁻¹,by positivity,?_⟩
  intro κ hκ L hL ε he he' n hn h hg
  obtain ⟨w,hw⟩ := Reduction.randomIndex κ (by linarith) ε he n _ (guaranteeScale hL h hg)
  rw [mul_assoc,inv_mul_le_iff₀ (by positivity)]
  have he₁ := he'.trans hb'.le
  rcases le_total 2 κ with hh|hh
  · exact (hb₁ κ hh ε he he' n hn _ _ hw).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  exact (hc κ hκ hh ε he he₁ n _ _ hw).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))

theorem strongOfCount : CountBound → StrongLowerBound := by
  intro counting k hk
  exact rateBeta counting (by norm_num : (0:ℝ) < 1/2) (by norm_num) hk

end
end Manuscript
