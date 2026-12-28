-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Curvature
import Manuscript.Section4.Maximum

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open MeasureTheory
variable {n : ℕ} {h : Fin n → ℝ} {w : Time n → ℝ}

lemma prefixMono (hw : law w) {f g : ℝ → ℝ} (hfg : ∀ t, f t ≤ g t) :
    prefixSum h w f ≤ prefixSum h w g := by
  unfold prefixSum expectation
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  dsimp only
  generalize List.take _ _ = l
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.map_cons,List.sum_cons];exact add_le_add (hfg b) ih

lemma paidBound (hw : law w) {t : ℝ} (ht : 0 < t) :
    0 ≤ prefixSum h w (fun b => loss b t) ∧
    prefixSum h w (fun b => loss b t) ≤ charge h w t := by
  have hzero : prefixSum h w (fun _ => 0) = 0 := by
    unfold prefixSum expectation
    apply sum_eq_zero
    intro i _
    dsimp only
    generalize List.take _ _ = l
    induction l with
    | nil => simp
    | cons b l ih => simpa using ih
  constructor
  · rw [← hzero]
    exact prefixMono hw (fun _ => le_max_left _ _)
  exact prefixMono hw (fun _ => le_add_of_nonneg_left (log_nonneg
    (le_add_of_nonneg_right (by positivity))))

lemma sqrtLog {H κ : ℝ} (hH : 0 < H) (hk : H < κ) :
    H < sqrt (κ*H) ∧ sqrt (κ*H) < κ ∧
      log (1/sqrt (κ*H)/(1/κ)) = log (κ/H)/2 := by
  have hp := hH.trans hk
  have hs := sqrt_pos.mpr (mul_pos hp hH)
  have he := sq_sqrt (mul_pos hp hH).le
  refine ⟨by nlinarith,by nlinarith,?_⟩
  rw [show 1/sqrt (κ*H)/(1/κ) = κ/sqrt (κ*H) by field_simp,
    log_div hp.ne' hs.ne',log_sqrt (mul_pos hp hH).le,log_mul hp.ne' hH.ne',log_div hp.ne' hH.ne']
  ring

lemma chooseCurvature {κ H d : ℝ} (hH : 0 < H) (hk : H < κ) (hd : 0 < d)
    (hw : law w) (hb : (∫ t in 1/κ..1/H, charge h w t/t) ≤ d) :
    ∃ k ∈ Set.Icc (sqrt (κ*H)) κ, (∀ i, h i ≠ k) ∧
      prefixSum h w (fun b => loss b (1/k)) ≤ 4*d/log (κ/H) := by
  obtain ⟨hs,ht,he⟩ := sqrtLog hH hk
  have hk' := hH.trans hk
  have hp := hH.trans hs
  have h₀ := one_div_pos.mpr hk'
  have h₁ := one_div_le_one_div_of_le hp ht.le
  have h₂ := one_div_le_one_div_of_le hH hs.le
  have hl := log_pos ((one_lt_div hH).mpr hk)
  have hi : IntervalIntegrable (fun t => charge h w t/t) volume (1/κ) (1/H) :=
    Kernel.totalInt h w Kernel.expense h₀ (h₁.trans h₂) (fun b => Kernel.expenseInt b _ _)
  have hm : (∫ t in 1/κ..1/sqrt (κ*H), charge h w t/t) ≤ d := by
    apply le_trans _ hb
    apply intervalIntegral.integral_mono_interval le_rfl h₁ h₂ _ hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t hh
    have h₃ := h₀.trans hh.1
    exact div_nonneg ((paidBound (h:=h) hw h₃).1.trans (paidBound hw h₃).2) h₃.le
  have hi' := hi.mono_set (show Set.uIcc (1/κ) (1/sqrt (κ*H)) ⊆ Set.uIcc (1/κ) (1/H) by
    rw [Set.uIcc_of_le h₁,Set.uIcc_of_le (h₁.trans h₂)]
    exact Set.Icc_subset_Icc_right h₂)
  have hh : ∀ t ∈ Set.uIcc (1/κ) (1/sqrt (κ*H)), t ≠ 0 := by
    rw [Set.uIcc_of_le h₁]
    exact fun _ ht => (h₀.trans_le ht.1).ne'
  by_contra! hbad
  have hj := intervalIntegral.integral_mono_ae_restrict h₁
    ((intervalIntegral.intervalIntegrable_one_div hh continuousOn_id).const_mul (4*d/log (κ/H))) hi'
  have hq : (∫ t in 1/κ..1/sqrt (κ*H), (4*d/log (κ/H))*(1/t)) ≤ d := by
    apply le_trans _ hm
    apply hj
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_mono Measure.restrict_le_self
      (Kernel.nonzeroAE h)] with t hy hn
    have hy' := h₀.trans_le hy.1
    have htk : 1/t ∈ Set.Icc (sqrt (κ*H)) κ := by
      constructor
      · rw [le_div_iff₀ hy']
        exact (mul_comm _ _).trans_le ((le_div_iff₀ hp).mp hy.2)
      rw [div_le_iff₀ hy']
      exact ((div_le_iff₀ hk').mp hy.1).trans_eq (mul_comm _ _)
    have hne : ∀ i, h i ≠ 1/t := by
      intro i hh'
      apply hn i
      rw [hh',mul_one_div,div_self hy'.ne',sub_self]
    have h₃ := hbad (1/t) htk hne
    rw [one_div_div,div_one] at h₃
    simp only [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (h₃.le.trans (paidBound hw hy').2) hy'.le
  rw [intervalIntegral.integral_const_mul,integral_one_div (fun h' => hh _ h' rfl),he] at hq
  field_simp at hq
  linarith

end
end Manuscript
