-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Padding

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma countCost (counting : CountBound) :
    ∃ B > 0, ∀ κ ≥ (2:ℝ), ∀ ε > 0, ε ≤ 1 → ∀ n : ℕ, 1 ≤ n →
    ∀ (h : Fin n → ℝ) (w : Time n → ℝ), random κ ε h w →
    ∀ k ≥ (2:ℝ), k ≤ κ → k^r ≤ 2*n →
    log (κ/(k/2))*log (1/ε)*k^r ≤ B*n := by
  obtain ⟨C,hC,hc⟩ := counting
  obtain ⟨Q,hQ,hq⟩ := Kernel.quadraticAverage
  have hr := sub_pos.mpr r_lt_one
  refine ⟨Q*C*2*2^r/(1-r),by positivity,?_⟩
  intro κ hk ε he he' n hn h w hw k h₁ h₂ h₃
  have hp : 0 < k := by linarith
  have hv : random k 1 h w := by
    refine decreaseK hp h₂ ⟨hw.1,fun u => (hw.2 u).trans ?_⟩
    exact mul_le_mul_of_nonneg_right he' (sq_nonneg _)
  have hc' := hc k (by linarith) (n+n) (by push_cast;linarith) _ _ (padRandom hv n)
  have ht := integratedWeight (h:=h) (w:=w) (B:=C*(2*n)) (show 0 < k/2 by positivity)
    (fun u hu hu' => by
      have hf := hc' u hu (by linarith)
      rw [padCount,Nat.cast_add,← two_mul] at hf
      exact hf)
  have hb := (hq κ (by linarith) ε he he' n h w hw (k/2) (by linarith) (by linarith)).2
  apply (mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_left ht
    (by positivity))) (rpow_pos_of_pos hp r).le).trans
  rw [rpow_sub (by positivity : 0 < k/2),rpow_one,Real.div_rpow hp.le (by norm_num)]
  have hnz := rpow_pos_of_pos hp r
  have htz := rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) r
  apply le_of_eq
  field_simp

end
end Manuscript
