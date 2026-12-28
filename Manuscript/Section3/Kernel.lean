-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.Convex.Deriv
import Manuscript.Section4.Core

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Kernel
open MeasureTheory intervalIntegral
def q (x : ℝ) := log (1+x)-log (1-x)
def k (x : ℝ) := q x / x
lemma q_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ q x := by
  by_cases h : x = 1
  · subst x
    simpa [q] using log_nonneg (show 1 ≤ (1:ℝ)+1 by norm_num)
  rw [q,← log_abs (1-x)]
  exact sub_nonneg.mpr (log_le_log (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm h)))
    (abs_le.mpr ⟨by linarith, by linarith⟩))
lemma k_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ k x := div_nonneg (q_pos hx) hx

lemma qDer {x : ℝ} (h : x ∈ Set.Ico (0:ℝ) 1) :
    HasDerivAt q (2/(1-x^2)) x := by
  have ha : 0 < 1+x := by linarith [h.1]
  have hb : 0 < 1-x := by linarith [h.2]
  have hc : 0 < 1-x^2 := by nlinarith [h.1,h.2]
  have ht := (((hasDerivAt_id' x).const_add 1).log ha.ne').sub
    (((hasDerivAt_id' x).const_sub 1).log hb.ne')
  rw [show 2/(1-x^2)=1/(1+x)-(-1)/(1-x) by field_simp;ring]
  exact ht

lemma qConvex : ConvexOn ℝ (Set.Ico 0 1) q := by
  apply MonotoneOn.convexOn_of_deriv (convex_Ico _ _)
    (fun x hx => (qDer hx).continuousAt.continuousWithinAt)
    (fun x hx => (qDer (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx y hy h
  have h₁ := interior_subset hx
  have h₂ := interior_subset hy
  rw [(qDer h₁).deriv,(qDer h₂).deriv]
  exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith [h₂.1,h₂.2])
    (sub_le_sub_left (pow_le_pow_left₀ h₁.1 h _) _)

lemma kMono : MonotoneOn k (Set.Ico 0 1) := by
  intro x hx y hy h
  rcases hx.1.eq_or_lt with ht|ht
  · rw [← ht,show k 0=0 by simp [k]]
    exact k_pos hy.1
  rcases h.eq_or_lt with h|h
  · rw [h]
  have hh := qConvex.slope_mono_adjacent ⟨le_rfl,zero_lt_one⟩ hy ht h
  rw [show q 0=0 by simp [q],sub_zero,sub_zero,div_le_div_iff₀ ht (sub_pos.mpr h)] at hh
  rw [k,k,div_le_div_iff₀ ht (ht.trans h)]
  linarith

lemma monoInt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable k volume a b := by
  apply MonotoneOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact kMono.mono fun x hx => ⟨ha.trans hx.1,hx.2.trans_lt hb⟩

lemma logInt (a b : ℝ) : IntervalIntegrable (fun x => log (1-x)) volume a b := by
  simpa using (intervalIntegrable_log' (a:=1-a) (b:=1-b)).comp_sub_left (c:=1)

lemma kInt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable k volume a b := by
  have hp (x : ℝ) (h : x ∈ Set.uIcc a b) : 0 < x := by
    rw [Set.uIcc_of_le hab] at h
    exact ha.trans_le h.1
  have h₁ : ContinuousOn (fun x => log (1+x)) (Set.uIcc a b) :=
    (continuous_const.add continuous_id).continuousOn.log (fun x h => (by linarith [hp x h] : 1+x ≠ 0))
  have h₂ : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a b) :=
    continuousOn_id.inv₀ fun x h => (hp x h).ne'
  change IntervalIntegrable (fun x => (log (1+x)-log (1-x))/x) volume a b
  simp only [div_eq_mul_inv]
  exact (h₁.intervalIntegrable.sub (logInt a b)).mul_continuousOn h₂

lemma kFull : IntervalIntegrable k volume 0 1 :=
  (monoInt (b:=1/2) le_rfl (by norm_num) (by norm_num)).trans
    (kInt (by norm_num) (by norm_num))

lemma qInv {x : ℝ} (hx : 0 < x) : q x⁻¹ = q x := by
  by_cases he : x=1
  · rw [he,inv_one]
  rw [q,q,show 1+x⁻¹ = (1+x)/x by field_simp;ring,
    show 1-x⁻¹ = -((1-x)/x) by field_simp;ring,log_neg_eq_log,
    log_div (by positivity) hx.ne',log_div (sub_ne_zero.mpr (Ne.symm he)) hx.ne']
  ring

theorem reciprocal {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, k x) = ∫ x in b⁻¹..a⁻¹, k x := by
  have hb := ha.trans_le hab
  have h := integral_comp_mul_deriv_of_deriv_nonpos (a:=a) (b:=b)
    (f:=fun x : ℝ => x⁻¹) (f':=fun x => -(x^2)⁻¹) (g:=k)
    (continuousOn_id.inv₀ fun x hx => by
      rw [Set.uIcc_of_le hab] at hx; exact (ha.trans_le hx.1).ne')
    (by
      rw [min_eq_left hab,max_eq_right hab]
      intro x hx
      simpa using hasDerivAt_inv (ha.trans hx.1).ne')
    (by intro x _; exact neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg _)))
  conv_rhs => rw [integral_symm,← h,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  have hp := ha.trans_le hx.1
  simp only [Function.comp_apply,k,qInv hp]
  field_simp

def κInt := ∫ x in (0:ℝ)..1, k x
def C := 1 + k (1/2) + 2*κInt

lemma κPos : 0 ≤ κInt := intervalIntegral.integral_nonneg zero_le_one (fun _ hx => k_pos hx.1)
lemma kHalf : 0 ≤ k (1/2) := k_pos (by norm_num)
lemma CPos : 0 < C := by unfold C; linarith [κPos,kHalf]
lemma subInt {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ x in a..b, k x) ≤ κInt :=
  intervalIntegral.integral_mono_interval ha hab hb
    ((ae_restrict_mem measurableSet_Ioc).mono fun _ hx => k_pos hx.1.le) kFull

lemma bigInt {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (∫ x in a..b, k x) ≤ κInt := by
  have hp := zero_lt_one.trans_le ha
  rw [reciprocal hp hab]
  exact subInt (inv_nonneg.mpr (hp.le.trans hab)) (inv_anti₀ hp hab) (inv_le_one_of_one_le₀ ha)

lemma finalInt {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in a..b, k x) ≤ C*min b 1 := by
  have hb := ha.trans_le hab
  rcases le_total b 1 with h|h
  · rw [min_eq_left h]
    rcases le_total b (1/2) with h'|h'
    · have ht := intervalIntegral.integral_mono_on (g:=fun _ => k (1/2)) hab (kInt ha hab)
        intervalIntegrable_const (fun x hx => kMono
          ⟨ha.le.trans hx.1,hx.2.trans_lt (by linarith)⟩ ⟨by norm_num,by norm_num⟩ (hx.2.trans h'))
      rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm] at ht
      exact ht.trans (mul_le_mul (by unfold C; linarith [κPos]) (by linarith)
        (sub_nonneg.mpr hab) CPos.le)
    exact (subInt ha.le hab h).trans (by
      have hh := mul_le_mul_of_nonneg_left h' CPos.le
      unfold C at *
      linarith [kHalf])
  rw [min_eq_right h,mul_one]
  rcases le_total 1 a with h'|h'
  · exact (bigInt h' hab).trans (by unfold C;linarith [κPos,kHalf])
  rw [← integral_add_adjacent_intervals (kInt ha h') (kInt zero_lt_one h)]
  unfold C
  linarith [kHalf,subInt ha.le h' le_rfl,bigInt le_rfl h]

theorem singleStep {a A b : ℝ} (ha : 0 < a) (hA : 0 < A) (hab : a ≤ 1/A) (hb : 0 < b) :
    (∫ t in a..1/A, q (t*b)/t) ≤ C/A * min (max b 0) A := by
  have he : (fun t => q (t*b)/t) = fun t => b * k (t*b) := by
    ext t
    unfold k
    by_cases ht : t=0
    · simp [ht]
    field_simp
  rw [he,intervalIntegral.integral_const_mul,integral_comp_mul_right _ hb.ne',
    smul_eq_mul,← mul_assoc,mul_inv_cancel₀ hb.ne',one_mul,max_eq_left hb.le]
  apply (finalInt (mul_pos ha hb) (mul_le_mul_of_nonneg_right hab hb.le)).trans_eq
  rw [one_div,inv_mul_eq_div]
  rcases le_total b A with h|h
  · rw [min_eq_left h,min_eq_left ((div_le_one hA).mpr h)]
    ring
  rw [min_eq_right h,min_eq_right ((one_le_div hA).mpr h),div_mul_cancel₀ _ hA.ne',mul_one]

end Kernel
end
end Manuscript
