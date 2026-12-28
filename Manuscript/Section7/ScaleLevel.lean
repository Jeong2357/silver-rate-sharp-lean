-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Insert
import Manuscript.AppendixB.AssemblyProof

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

lemma cutCount (hd : D.std B M) (hh : y < log D.H) :
    ecount D (cuts D y) ≤ D.mass*(X y)^(-r) := by
  apply le_trans _ (hd.2.2.2.2.2.2.2.1 (X y) (exp_pos _) ((lt_log_iff_exp_lt hd.2.1).mp hh).le)
  unfold ecount Data.avg N expectation
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hd.2.2.2.2.2.1.1.1 _)
  change (((cuts D y).filter (· ≤ i.val)).card:ℝ) ≤ num ((List.ofFn D.h).take i.val) (X y)
  rw [countEq D _ (Nat.le_of_lt_succ i.isLt),Upper.rightCuts D (Nat.le_of_lt_succ i.isLt)]
  simp only [tagCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card (Upper.rightActive D i.val y).2.1)

lemma compareF (hd : D.std B M) {z : ℝ} (hy : 0 < y) (h : P D y/6 ≤ P D z) :
    -((X z)^(-r))*F D z ≤ D.avg fun i =>
      ∑ v ∈ (cuts D z).filter (· ≤ i), term D y (prev (cuts D z) v) v := by
  have hp := Upper.pPos (zero_lt_one.trans hd.1) hy
  have hx : 0 < X z := exp_pos _
  rw [F,← mul_assoc,rpow_neg hx.le,neg_mul,inv_mul_cancel₀ (rpow_pos_of_pos hx _).ne',
    ← avgMul]
  apply avgMono hd.2.2.2.2.2.1.1
  intro i _
  rw [neg_one_mul,← sum_neg_distrib]
  apply sum_le_sum
  intro v hv
  have hv' := hx.trans (mem_filter.mp (mem_filter.mp hv).1).2
  have hs := posSum D (prev (cuts D z) v) v
  have hz := (by positivity : 0 < P D y/6).trans_le h
  rw [← log_inv,inv_div,term]
  exact log_le_log (by positivity) (div_le_div_of_nonneg_left hv'.le (by positivity) (by linarith))

lemma rhoSize : 0 < log rho ∧ log rho < 1 := by
  refine ⟨log_pos (by linarith [rho_gt_two]),(log_lt_iff_lt_exp Sharp.pos).mpr ?_⟩
  nlinarith [rho_sq,Real.exp_one_gt_d9]

lemma xShift (y : ℝ) (l : ℕ) : X (y-l*log rho) = X y/rho^l := by
  rw [X,X,exp_sub,← log_pow,exp_log (pow_pos Sharp.pos l)]

lemma shifted (hd : D.std B M) (ht : star t D.H) (hy : 4 ≤ y) (hyt : y ≤ t) (hl : l ≤ 2) :
    P D y/6 ≤ P D (y-l*log rho) := by
  have hp : (l:ℝ) ≤ 2 := by exact_mod_cast hl
  have hq : 0 ≤ l*log rho := mul_nonneg (Nat.cast_nonneg l) rhoSize.1.le
  have hh : 1 ≤ y-l*log rho := by
    linarith [mul_le_mul_of_nonneg_right hp rhoSize.1.le,rhoSize.2]
  have hk : D.H ≤ D.κ := by linarith [hd.2.1,hd.2.2.1]
  have hz := zero_lt_one.trans_le hh
  have hx : 0 < X y := exp_pos _
  have hw := Sharp.pos
  rw [P,P,(scaleCentral D t ht hk y ⟨by linarith,hyt⟩).2,
    (scaleCentral D t ht hk _ ⟨hh,by linarith⟩).2,xShift,div_div,div_div]
  apply div_le_div_of_nonneg_left hx.le (by positivity)
  rw [mul_comm (y^8)]
  apply mul_le_mul _ (pow_le_pow_left₀ hz.le (by linarith) _) (by positivity) (by norm_num)
  exact (pow_le_pow_right₀ (by linarith [rho_gt_two] : 1 ≤ rho) hl).trans (by nlinarith [rho_sq])

theorem levelEstimate : levelsF := by
  intro B _
  refine ⟨4,by norm_num,1,le_rfl,?_⟩
  intro D hd t ht y hy l hl
  have he : cuts D (y-l*log rho) = level D y l := by rw [cuts,xShift];rfl
  have hx : 0 < X y := exp_pos _
  have hr := Sharp.pos
  have hu := compareF hd (by linarith [hy.1]) (shifted hd ht hy.1 hy.2 hl)
  rw [he,xShift,div_rpow hx.le (by positivity),rpow_neg (pow_nonneg hr.le l),
    ← rpow_natCast_mul hr.le,mul_comm (l:ℝ),rpow_mul_natCast hr.le,rho_r,
    div_inv_eq_mul,mul_comm ((X y)^(-r)),← neg_mul] at hu
  exact hu

end Level

end
end Manuscript
