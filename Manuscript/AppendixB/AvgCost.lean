-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Risk

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {C₁ c₁ C A K₀ : ℝ} {E : Finset ℕ} {L : ℕ → ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

def bound (C c₁ K₀ A J Q : ℝ) := 8+2*A+(totalCost c₁ K₀+1)*J+4*C*Q

lemma avgCost {B₀ M J Q : ℝ} (hd : D.std B₀ M) (hy : 2 ≤ y) (hh : y < log D.H)
    (hl : 2 ≤ Λ D y) (hp : 0 < Y D y)
    (hc : 0 < C₁) (hc' : 0 < c₁) (hk : 0 < K₀) (hC : 0 < C) (hA : 0 < A)
    (ha : assembly D y C₁ c₁ A T E L b) (ho : ordinaryFamily D y C₁ c₁ C L)
    (hb : badFamily D y K₀ B)
    (he : D.avg (budget D y T) ≤ J*D.mass*(X y)^(-r)*errorTerm D y)
    (hu : (Λ D y)^(-r/4) ≤ Q*errorTerm D y)
    (hv : D.avg (workCost D y T (selectBlock D y T E L b B)) ≤
      D.avg (fun i => risk (tag D y T i))) :
    D.avg (fun i => ∑ j ∈ T.filter (· ≤ i), due D y C₁ c₁ T E b j) ≤
      bound C c₁ K₀ A J Q*D.mass*(X y)^(-r)*errorTerm D y := by
  have hw := hd.2.2.2.2.2.1.1
  have ht := hv.trans (logRisk hd hl hp hy hh ha.1)
  obtain ⟨hm,hm'⟩ := rootRoom hd hy hh
  have hs : 1 ≤ mass D y*errorTerm D y :=
    le_trans (by simpa using Real.sqrt_le_sqrt hm) hm'
  have hi := smallInv hd hy hh hl hu
  have hh' := mul_le_mul_of_nonneg_left (rcount hd hh ha.1)
    (div_pos hC (by linarith : 0 < Λ D y)).le
  have h₁ := mul_le_mul_of_nonneg_left hi
    (show 0 ≤ C*(4*mass D y) by have := zero_lt_one.trans_le hm
                                positivity)
  rw [mul_one_div] at h₁
  have h₂ : 0 < totalCost c₁ K₀ := by unfold totalCost K rateCost; positivity
  have hc₀ : D.avg (fun i => ∑ j ∈ T.filter (· ≤ i), due D y C₁ c₁ T E b j) ≤
      D.avg (fun i => workCost D y T (selectBlock D y T E L b B) i+totalCost c₁ K₀*budget D y T i+
        C/Λ D y*(kept D y T i).card+2*A) :=
    avgMono hw (fun _ h => costCompare hl hp hy hc hc' hk hC hA ha ho hb h)
  rw [avgSum,avgSum,avgSum,avgMul D (totalCost _ _),avgMul D (C/Λ D y),avgConst hw] at hc₀
  have h₃ := mul_le_mul_of_nonneg_left he h₂.le
  have h₄ := mul_le_mul_of_nonneg_left hs hA.le
  unfold bound
  unfold mass at ht hs hh' h₁ h₄
  rw [div_eq_mul_inv] at h₁
  rw [div_eq_mul_inv C] at hh' hc₀
  linarith only [hc₀,ht,hs,h₄,hh',h₁,he,h₃]

end Chain

end
end Manuscript
