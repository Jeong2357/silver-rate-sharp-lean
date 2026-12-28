-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.UpperProof
import Manuscript.AppendixB.CompareCost

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {B M : ℝ}
def mass (D : Data) (y : ℝ) := D.mass*(X y)^(-r)

lemma countAt (hd : D.std B M) (hh : y < log D.H) :
    N D.h D.w (X y/rho^2) ≤ 4*mass D y := by
  have hx : 0 < X y := exp_pos _
  have hp : 1 ≤ rho^2 := one_le_pow₀ (by linarith [rho_gt_two])
  have hp₀ := zero_lt_one.trans_le hp
  have hl := (lt_log_iff_exp_lt hd.2.1).mp hh
  apply (hd.2.2.2.2.2.2.2.1 _ (div_pos hx hp₀) ((div_le_self hx.le hp).trans hl.le)).trans
  rw [div_rpow hx.le hp₀.le,rpow_neg hp₀.le,show (rho^2)^r = 4 from Sharp.four,mass]
  exact le_of_eq (by ring)

lemma rcount (hd : D.std B M) (hh : y < log D.H) (ha : admissibleT D y T) :
    D.avg (fun i => ((kept D y T i).card:ℝ)) ≤ 4*mass D y := by
  apply le_trans _ (countAt hd hh)
  unfold Data.avg N expectation
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hd.2.2.2.2.2.1.1.1 _)
  change ((kept D y T i.val).card:ℝ) ≤ num ((List.ofFn D.h).take i.val) (X y/rho^2)
  rw [countEq D _ (Nat.le_of_lt_succ i.isLt)]
  simp only [tagCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro j hj
  obtain ⟨hu,h₀⟩ := mem_filter.mp (ha.2 (keptSub _ _ _ _ hj))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hu).1,keptLe hj⟩,h₀.le⟩

lemma rootRoom (hd : D.std B M) (hy : 2 ≤ y) (hh : y < log D.H) :
    1 ≤ mass D y ∧ √(mass D y) ≤ mass D y*errorTerm D y := by
  obtain ⟨_,_,hn,h₁,h₂⟩ := errorParams hd hy hh
  have hx : 0 < X y := exp_pos _
  have hm : 0 < mass D y := mul_pos (massPos hd) (rpow_pos_of_pos hx _)
  have he : mass D y*(X y/D.H)^r = N D.h D.w D.H := massRatio D hd.2.1
  have h₃ : 1 ≤ mass D y := hn.trans (he.ge.trans (mul_le_of_le_one_right hm.le
    (rpow_le_one h₁.le h₂.le r_pos.le)))
  refine ⟨h₃,?_⟩
  have h₄ := (rpow_le_rpow_of_exponent_ge h₁ h₂.le
    (show (1:ℝ)/30 ≤ r/2 by linarith [r_bounds.1]))
  have hp := sqrt_pos.mpr (zero_lt_one.trans_le hn)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right h₄ hp.le).trans (errorLower hd hy hh).2.2.2) hm.le)
  rw [← mul_div_assoc,le_div_iff₀ hp,← he,sqrt_mul hm.le,← mul_assoc,mul_self_sqrt hm.le,
    sqrt_eq_rpow,← rpow_mul h₁.le,show r*(1/2) = r/2 by ring]

end Chain

end
end Manuscript
