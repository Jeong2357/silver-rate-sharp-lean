-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Truncation

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

def qAny := 2*p/(1+p)
lemma qAnySpec : 1 < qAny ∧ (1+r)/2*qAny = 1 := by
  have hp := p_pos
  constructor
  · rw [qAny,one_lt_div (by positivity)];linarith [p_gt_one]
  rw [qAny]
  field_simp
  linarith [pr]

lemma recordCost (counting : CountBound) (last : LastIterateBounds) :
    ∃ B > 0, ∀ n : ℕ, ∀ h : Fin (n+1) → ℝ,
    2 ≤ h (Fin.last n) → (∀ i, h i ≤ h (Fin.last n)) → R 1 h false ≤ 1/16 →
    (1/(R 1 h false).toReal)^((1+r)/2) ≤ B*((n+1:ℕ):ℝ) := by
  obtain ⟨B,hB,hb⟩ := truncateUpper counting last
  obtain ⟨C,hC,hc⟩ := maxFloor
  refine ⟨(16+C)*B,by positivity,?_⟩
  intro n h hm hh hr
  obtain ⟨hf,hp,hp',hs,hs'⟩ := sizeFloor (Nat.succ_pos _) hr
  let κ := 1/(R 1 h false).toReal
  let M := h (Fin.last n)
  change 2 ≤ M at hm
  have hm' : 0 < M := by linarith
  have hk : 0 < κ := by unfold κ;positivity
  have he : κ*√(R 1 h false).toReal = √κ := by
    unfold κ
    rw [one_div,Real.sqrt_inv]
    apply mul_right_cancel₀ (sqrt_pos.mpr hp).ne'
    rw [mul_assoc,← sq,sq_sqrt hp.le,inv_mul_cancel₀ hp.ne',inv_mul_cancel₀ (sqrt_pos.mpr hp).ne']
  have h₁ : κ ≤ (16+C)*min (S h) (S h*√κ/M) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min (by change κ ≤ 16*S h at hs';linarith [mul_pos hC (show 0 < S h by linarith)]) ?_
    rw [← mul_div_assoc,le_div_iff₀ hm']
    have h₂ : κ*M ≤ C*√κ*S h := by
      apply (mul_le_mul_of_nonneg_left (hc n h hm hh hr) hk.le).trans
      rw [← he]; exact le_of_eq (by ring)
    linarith [mul_pos (show 0 < S h by linarith) (sqrt_pos.mpr hk)]
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_left ((truncateLower h hm' (sqrt_nonneg κ) hh).trans
    (hb (n+1) (Nat.succ_pos _) h hr)) (by positivity))
  change κ^((1+r)/2) ≤ _
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hk ((1-r)/2))
  rw [← rpow_add hk,show (1+r)/2+(1-r)/2 = 1 by ring,rpow_one]
  change κ ≤ (16+C)*(B*((n+1:ℕ):ℝ)*κ^((1-r)/2)) at h₃
  linarith only [h₃]

end
end Manuscript
