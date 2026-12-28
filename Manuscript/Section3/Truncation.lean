-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.LastLaw

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {n : ℕ} {h : Fin n → ℝ}

lemma truncateUpper (counting : CountBound) (last : LastIterateBounds) :
    ∃ B > 0, ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ, R 1 h false ≤ 1/16 →
    let κ := 1/(R 1 h false).toReal
    (∑ i, min (max (h i) 0) (√κ)) ≤ B*n*κ^((1-r)/2) := by
  obtain ⟨c,hc,hq⟩ := last.1
  obtain ⟨C,hC,hQ⟩ := counting
  let m := ⌈c^(-r)⌉₊
  have ht := sub_pos.mpr r_lt_one
  refine ⟨C*(1+(m:ℝ))/(1-r),by positivity,?_⟩
  intro n hn h hr κ
  obtain ⟨_,hp,hp',_⟩ := sizeFloor hn hr
  have hk : 1 ≤ κ := (le_div_iff₀ hp).mpr (by linarith)
  have hk₀ : 0 < κ := lt_of_lt_of_le zero_lt_one hk
  have hu : κ^r ≤ ((n+m*n:ℕ):ℝ) := by
    apply (timeCost hc hn hr (hq 1 one_pos n hn h)).trans
    push_cast
    apply le_add_of_nonneg_of_le (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
  have hv := hQ κ hk _ hu _ _ (padRandom (randomLast hn hr) (m*n))
  have h₁ := sqrt_pos.mpr hk₀
  have h₂ : √κ ≤ κ := by nlinarith [sq_sqrt hk₀.le]
  have h₃ := integratedWeight (h:=h) (w:=lastLaw n) (B:=C*((n+m*n:ℕ):ℝ)) h₁
    (fun u hu' hu'' => by simpa only [padCount] using hv u hu' (hu''.trans h₂))
  rw [← layerCake _ _ _ (lastValid _) _ h₁,lastPrefix] at h₃
  apply h₃.trans
  rw [sqrt_eq_rpow,← rpow_mul hk₀.le,show 1/(2:ℝ)*(1-r) = (1-r)/2 by ring]
  push_cast
  exact le_of_eq (by ring)

lemma truncateLower (h : Fin n → ℝ) {M z : ℝ} (hm : 0 < M) (hz : 0 ≤ z)
    (hh : ∀ i, h i ≤ M) :
    min (S h) (S h*z/M) ≤ ∑ i, min (max (h i) 0) z := by
  rcases le_total M z with ht|ht
  · apply (min_le_left _ _).trans
    apply sum_le_sum
    intro i _
    exact le_min le_rfl (max_le ((hh i).trans ht) hz)
  apply (min_le_right _ _).trans
  rw [S,sum_mul,sum_div]
  apply sum_le_sum
  intro i _
  rw [div_le_iff₀ hm, min_mul_of_nonneg _ _ hm.le]
  exact le_min (mul_le_mul_of_nonneg_left ht (le_max_right _ _))
    ((mul_le_mul_of_nonneg_right (max_le (hh i) hm.le) hz).trans_eq (mul_comm _ _))

end
end Manuscript
