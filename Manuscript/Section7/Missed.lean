-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Violations

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma other (hy : 1000^50 ≤ y) (D : Data) (i : ℕ) :
    ((extra D y i).card : ℝ) ≤ ∑ v ∈ extra D y i, fee D y v := by
  have hx : 0 < X y := exp_pos _
  have hv : low y ≤ X y/rho^2 := by
    unfold low
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hx.le
    apply (Geometry.small hy).2.2.1.trans
    exact one_div_le_one_div_of_le (pow_pos Sharp.pos _) (by nlinarith [rho_sq])
  rw [← mul_one ((extra D y i).card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro v hh
  obtain ⟨hm,_,hn⟩ := mem_filter.mp (mem_filter.mp hh).1
  have hu := hv.trans (mem_filter.mp hm).2.le
  simp only [fee,rareStep,if_pos (And.intro hu hn),tagCount,closeStep]
  split_ifs <;> norm_num

lemma countFilter (D : Data) (y : ℝ) (i : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (∑ j ∈ prefixCuts D y i, if p j then (1:ℝ) else 0) =
      (((cuts D y).filter p).filter (· ≤ i)).card := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,prefixCuts,filter_filter,filter_filter]
  simp only [and_comm]

lemma missedPrice (hd : D.std B M) (hy : 1000^50 ≤ y) :
    missed D y ≤ ecount D (longSet D y) + 2*truncated D (fee D y) + truncated D (clip D y) := by
  have hh := (Geometry.small hy).1
  unfold missed ecount truncated
  rw [← avgSum,← avgMul,← avgSum,← avgSum]
  apply avgMono hd.2.2.2.2.2.1.1
  intro i _
  have hu := sum_le_sum (s:=prefixCuts D y i) fun j hj => cutPrice hh (mem_filter.mp hj).1
  simp only [sum_add_distrib,countFilter] at hu
  change _ + ((extra D y i).card:ℝ) ≤ _
  unfold longSet
  linarith only [hu,cutTotal (feePos D y) D y i,cutTotal (clipPos D hh) D y i,
    endTotal (feePos D y) (feeZero D hh) D y i,other hy D i]

lemma splitFee (D : Data) (y : ℝ) :
    truncated D (fee D y) = N D.h D.w (cap y) +
      truncated D (rareStep D y) + truncated D (closeStep D y) := by
  unfold truncated fee
  simp only [sum_add_distrib,avgSum]
  congr 2
  unfold Data.avg N expectation
  exact sum_congr rfl fun i _ => congrArg (D.w i * ·) (countEq D i.val (Nat.le_of_lt_succ i.isLt) (cap y)).symm

end Few

end
end Manuscript
