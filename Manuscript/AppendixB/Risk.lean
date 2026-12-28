-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.MassRoot

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {B M : ℝ}

lemma avgLog (hw : law D.w) {f : ℕ → ℝ} (hp : ∀ i, 0 < f i)
    {z : ℝ} (hz : 0 < z) (hm : D.avg f ≤ z) :
    D.avg (fun i => log (f i)) ≤ log z := by
  have hh : D.avg (fun i => f i/z) ≤ 1 := by
    unfold Data.avg expectation
    simp_rw [← mul_div_assoc]
    rw [← sum_div,div_le_iff₀ hz,one_mul]
    exact hm
  have hj := jensenLog (f:=fun i : Time D.n => f i.val/z) hw (fun i _ => div_pos (hp _) hz) hh
  change D.avg (fun i => log (f i/z)) ≤ 0 at hj
  simp_rw [log_div (hp _).ne' hz.ne'] at hj
  rw [avgDiff,avgConst hw] at hj
  exact sub_nonpos.mp hj

lemma logCount (hd : D.std B M) (hy : 2 ≤ y) (hh : y < log D.H) (ha : admissibleT D y T) :
    D.avg (fun i => log (((kept D y T i).card:ℝ)+2)) ≤ 6*(mass D y*errorTerm D y) := by
  have hw := hd.2.2.2.2.2.1.1
  obtain ⟨h₀,h₁⟩ := rootRoom hd hy hh
  have h₂ := zero_lt_one.trans_le h₀
  have hu : D.avg (fun i => ((kept D y T i).card:ℝ)+2) ≤ 6*mass D y := by
    rw [avgSum,avgConst hw]
    linarith [rcount hd hh ha]
  apply (avgLog hw (fun _ => by positivity) (by positivity) hu).trans
  have hp : 0 < 6*mass D y := by positivity
  have hv := log_le_sub_one_of_pos (sqrt_pos.mpr hp)
  rw [log_sqrt hp.le,sqrt_mul (by norm_num : (0:ℝ) ≤ 6)] at hv
  have ht : √(6:ℝ) ≤ 3 := sqrt_le_iff.mpr (by norm_num)
  linarith only [hv,h₁,mul_le_mul_of_nonneg_right ht (sqrt_nonneg (mass D y))]

lemma logRisk (hd : D.std B M) (hl : 2 ≤ Λ D y) (hp : 0 < Y D y)
    (hy : 2 ≤ y) (hh : y < log D.H) (ha : admissibleT D y T) :
    D.avg (fun i => risk (tag D y T i)) ≤
    2+D.avg (budget D y T)+6*(mass D y*errorTerm D y) := by
  have hw := hd.2.2.2.2.2.1.1
  have hh' := avgMono (D:=D) (f:=fun i => (chargeIndex D y T i:ℝ))
    (g:=fun i => budget D y T i+1) hw (fun i _ => (tailLoss hl hp i).2)
  rw [avgSum,avgConst hw] at hh'
  unfold risk tag
  rw [avgSum,avgSum,avgConst hw]
  linarith only [hh',logCount hd hy hh ha]

lemma smallInv {K M : ℝ} (hd : D.std B M) (hy : 2 ≤ y) (hh : y < log D.H)
    (hl : 2 ≤ Λ D y) (h : (Λ D y)^(-r/4) ≤ K*errorTerm D y) :
    1/Λ D y ≤ K*errorTerm D y := by
  apply le_trans _ h
  rw [one_div,← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le (by linarith) (by linarith [r_lt_one])

end Chain

end
end Manuscript
