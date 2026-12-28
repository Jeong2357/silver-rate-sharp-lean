-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.LongSum

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open MeasureTheory
variable {D : Data} {B M A A' : ℝ}

lemma topBudget :
    ∃ C > 0, ∀ B M : ℝ, ∀ D : Data, D.std B M → ∀ a : ℝ, 1 ≤ a → a ≤ D.H →
    (∫ t in 1/D.κ..1/a, charge D.h D.w t/t) ≤ C*D.mass*a^(-r) := by
  obtain ⟨C,hC,hQ⟩ := Kernel.quadraticAverage
  have hr := sub_pos.mpr r_lt_one
  refine ⟨C/(1-r),by positivity,?_⟩
  intro B M D hd a ha hH
  obtain ⟨hk,h₁,h₂,_,_,hw,_,hs,_⟩ := hd
  have hp := zero_lt_one.trans_le ha
  have ht := (hQ D.κ hk.le 1 zero_lt_one le_rfl D.n D.h D.w hw a ha (by linarith)).1
  apply ht.trans
  apply (mul_le_mul_of_nonneg_left
    (integratedWeight hp (fun u hu hu' => hs u hu (hu'.trans hH))) (div_pos hC hp).le).trans_eq
  rw [rpow_sub hp,rpow_one,rpow_neg hp.le]
  have h := rpow_pos_of_pos hp r
  field_simp

lemma logExtract (hd : D.std B M) (ha' : 1 ≤ A') (ha : A' < A) (hk : A ≤ D.κ) :
    prefixSum D.h D.w (price A) * log (A/A') ≤
       (∫ t in 1/D.κ..1/A', charge D.h D.w t/t) := by
  have hp' := zero_lt_one.trans_le ha'
  have hp := hp'.trans ha
  have hk' := hp.trans_le hk
  have hl := one_div_le_one_div_of_le hp hk
  have hu := one_div_le_one_div_of_le hp' ha.le
  have h₀ := one_div_pos.mpr hk'
  have hw := hd.2.2.2.2.2.1.1
  have hi : IntervalIntegrable (fun t => charge D.h D.w t/t) volume (1/D.κ) (1/A') :=
    Kernel.totalInt D.h D.w Kernel.expense h₀ (hl.trans hu) (fun b => Kernel.expenseInt b _ _)
  have hh : ∀ t ∈ Set.uIcc (1/A) (1/A'), t ≠ 0 := by
    rw [Set.uIcc_of_le hu]
    exact fun _ ht => ((h₀.trans_le hl).trans_le ht.1).ne'
  have hs := hi.mono_set (show Set.uIcc (1/A) (1/A') ⊆ Set.uIcc (1/D.κ) (1/A') by
    rw [Set.uIcc_of_le hu,Set.uIcc_of_le (hl.trans hu)];exact Set.Icc_subset_Icc_left hl)
  have hq : (∫ t in 1/A..1/A', prefixSum D.h D.w (price A) * (1/t)) ≤
      ∫ t in 1/A..1/A', charge D.h D.w t/t := by
    apply intervalIntegral.integral_mono_on hu
      ((intervalIntegral.intervalIntegrable_one_div hh continuousOn_id).const_mul _) hs
    intro t ht
    have ht' := (h₀.trans_le hl).trans_le ht.1
    rw [← mul_div_assoc,mul_one]
    apply div_le_div_of_nonneg_right _ ht'.le
    apply prefixMono hw
    intro b
    apply le_add_of_le_of_nonneg _ (le_max_left _ _)
    unfold price
    apply log_le_log (by positivity)
    rw [div_eq_inv_mul]
    apply add_le_add_right
    exact mul_le_mul_of_nonneg_right (by rw [← one_div];exact ht.1) (abs_nonneg _)
  rw [intervalIntegral.integral_const_mul,integral_one_div (fun ht => hh _ ht rfl),
    show 1/A'/(1/A)=A/A' by field_simp] at hq
  apply hq.trans
  apply intervalIntegral.integral_mono_interval hl hu le_rfl _ hi
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h := h₀.trans ht.1
  exact div_nonneg ((paidBound (h:=D.h) hw h).1.trans (paidBound hw h).2) h.le

def lowerMid (D : Data) (y : ℝ) := min D.H (X y * (Λ D y)^((1:ℝ)/4))
lemma midLog {y : ℝ} (hy : 2 ≤ y) (hl : 2 ≤ Λ D y) (hH : 1 ≤ D.H) :
    1 ≤ lowerMid D y ∧ lowerMid D y < mid D y ∧
    log (Λ D y)/4 ≤ log (mid D y/lowerMid D y) := by
  have hx : 1 ≤ X y := Real.one_le_exp (by linarith)
  have hp : 0 < Λ D y := by linarith
  have ht : 1 < Λ D y := by linarith
  let w := (Λ D y)^((1:ℝ)/4)
  have hw : 1 < w := Real.one_lt_rpow ht (by norm_num)
  have ha : 1 ≤ lowerMid D y := le_min hH (one_le_mul_of_one_le_of_one_le hx hw.le)
  have ha' := zero_lt_one.trans_le ha
  have he : w ≤ mid D y/lowerMid D y := by
    rw [le_div_iff₀ ha',mid,sqrt_eq_rpow,
      show (1:ℝ)/2=1/4+1/4 by ring,rpow_add hp]
    exact (mul_le_mul_of_nonneg_left (min_le_right D.H (X y*w)) (zero_lt_one.trans hw).le).trans_eq
      (by unfold w; ring)
  refine ⟨ha,(one_lt_div ha').mp (hw.trans_le he),?_⟩
  have hh := log_le_log (zero_lt_one.trans hw) he
  rw [show log w=log (Λ D y)/4 by unfold w; rw [log_rpow hp];ring] at hh
  exact hh

end
end Manuscript
