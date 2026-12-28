-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.JensenChain
import Manuscript.Section4.Layer
import Manuscript.Section3.Expenses

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Kernel
open MeasureTheory Filter
variable {n : ℕ}
def totalCost (h : Fin n → ℝ) (w : Time n → ℝ) (g : ℝ → ℝ → ℝ) (t : ℝ) :=
  prefixSum h w (fun b => g b t)/t

lemma totalFn (h : Fin n → ℝ) (w : Time n → ℝ) (g : ℝ → ℝ → ℝ) :
    totalCost h w g = fun t => ∑ i, w i * cost ((List.ofFn h).take i.val) g t := by
  ext t
  simp only [totalCost,prefixSum,expectation,cost,← mul_div_assoc,← sum_div]

lemma totalInt (h : Fin n → ℝ) (w : Time n → ℝ) (g : ℝ → ℝ → ℝ)
    {a d : ℝ} (ha : 0 < a) (had : a ≤ d) (hg : ∀ b, IntervalIntegrable (g b) volume a d) :
    IntervalIntegrable (totalCost h w g) volume a d := by
  rw [totalFn]
  have hi (i : Time n) (_ : i ∈ univ) :=
    (costInt ha had ((List.ofFn h).take i.val) g hg).const_mul (w i)
  simpa only [sum_fn] using! IntervalIntegrable.sum univ hi

lemma totalEstimate {a A : ℝ} (ha : 0 < a) (hA : 0 < A) (haA : a ≤ 1/A)
    (h : Fin n → ℝ) (w : Time n → ℝ) (hw : law w) :
    (∫ t in a..1/A, totalCost h w bill t) ≤ C/A * ∫ u in (0:ℝ)..A, N h w u := by
  rw [totalFn,← layerCake n h w hw A hA]
  have hi (i : Time n) (_ : i ∈ univ) :=
    (costInt ha haA ((List.ofFn h).take i.val) bill (fun b => billInt b _ _)).const_mul (w i)
  rw [intervalIntegral.integral_finsetSum hi]
  unfold prefixSum expectation
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  dsimp
  rw [intervalIntegral.integral_const_mul,mul_left_comm (C/A)]
  exact mul_le_mul_of_nonneg_left (listEstimate ha hA haA _) (hw.1 i)

lemma nonzeroAE (h : Fin n → ℝ) : ∀ᵐ t : ℝ ∂volume, ∀ i, 1-t*h i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  by_cases he : h i = 0
  · simp [he]
  filter_upwards [volume.ae_ne (1/h i)] with t ht
  intro hh
  exact ht ((eq_div_iff he).mpr (sub_eq_zero.mp hh).symm)

lemma lossLower (h : Fin n → ℝ) (w : Time n → ℝ) (hw : law w) (t : ℝ) (ht : 0 < t) :
    -prefixSum h w (fun b => log |1-t*b|) ≤ prefixSum h w (fun b => loss b t) ∧
    prefixSum h w (fun b => loss b t) ≤ charge h w t := by
  have aux (l : List ℝ) :
      -(l.map (fun b => log |1-t*b|)).sum ≤ (l.map (fun b => loss b t)).sum ∧
      (l.map (fun b => loss b t)).sum ≤ (l.map (fun b => log (1+t*|b|)+loss b t)).sum := by
    induction l with
    | nil => simp
    | cons b l ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [neg_add]
      exact ⟨add_le_add (le_max_right _ _) ih.1,add_le_add (le_add_of_nonneg_left
        (log_nonneg (le_add_of_nonneg_right (by positivity)))) ih.2⟩
  unfold charge prefixSum expectation
  rw [← sum_neg_distrib]
  constructor
  · apply sum_le_sum
    intro i _
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (aux _).1 (hw.1 i)
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (aux _).2 (hw.1 i)

lemma sandwichAvg {κ ε : ℝ} (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε ≤ 1) (h : Fin n → ℝ)
    (w : Time n → ℝ) (hw : random κ ε h w) (t : ℝ) (ht : t ∈ Set.Icc (1/κ) 1)
    (hn : ∀ i, 1-t*h i ≠ 0) :
    charge h w t / t ≤ 2*totalCost h w bill t ∧ log (1/ε) / 2 * (1/t) ≤ charge h w t / t := by
  have hp := (one_div_pos.mpr (zero_lt_one.trans_le hk)).trans_le ht.1
  let f := fun b => log |1-t*b|
  let b := fun v => bill v t
  have h₁ := (lossLower h w hw.1 t hp).1.trans (lossLower h w hw.1 t hp).2
  have h₂ : charge h w t ≤ 2*prefixSum h w b + prefixSum h w f := by
    unfold charge prefixSum expectation
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm,← mul_add]
    exact mul_le_mul_of_nonneg_left (listSandwich _ hp).2 (hw.1.1 i)
  have hj : prefixSum h w f ≤ -(log (1/ε))/2  := by
    obtain ⟨eq,hu,hv⟩ := Reduction.jensenChain hk he hw t ht hn
    exact eq.le.trans (hu.trans hv)
  have hh := log_nonneg ((one_le_div he).mpr he')
  change _ ≤ 2*(prefixSum h w b/t) ∧ _ ≤ charge h w t / t
  rw [← mul_div_assoc,← mul_div_assoc,mul_one]
  change -prefixSum h w f ≤ _ at h₁
  constructor <;> apply div_le_div_of_nonneg_right _ hp.le <;> linarith

theorem averageBound {κ ε : ℝ} (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε ≤ 1)
    (h : Fin n → ℝ) (w : Time n → ℝ) (hw : random κ ε h w)
    (A : ℝ) (ha : 1 ≤ A) (hA : A ≤ κ) :
    (∫ t in 1/κ..1/A, charge h w t/t) ≤ 2*C/A * ∫ u in (0:ℝ)..A, N h w u := by
  have hp := zero_lt_one.trans_le hk
  have h0 := one_div_pos.mpr hp
  have h₁ := zero_lt_one.trans_le ha
  have hd := one_div_le_one_div_of_le h₁ hA
  have hi := totalInt h w bill h0 hd (fun b => billInt b _ _)
  have hj := totalInt h w expense h0 hd (fun b => expenseInt b _ _)
  have hb := totalEstimate h0 h₁ hd h w hw.1
  have hn := ae_mono (Measure.restrict_le_self (s:=Set.Icc (1/κ) (1/A))) (nonzeroAE h)
  have hf : ∀ᵐ t ∂volume.restrict (Set.Icc (1/κ) (1/A)),
      charge h w t / t ≤ 2*totalCost h w bill t ∧
      log (1/ε) / 2 * (1/t) ≤ charge h w t / t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,hn] with t ht hne
    exact sandwichAvg hk he he' h w hw t ⟨ht.1,ht.2.trans ((div_le_one h₁).mpr ha)⟩ hne
  have hq := intervalIntegral.integral_mono_ae_restrict hd hj (hi.const_mul 2) (hf.mono fun _ ht => ht.1)
  rw [intervalIntegral.integral_const_mul] at hq
  rw [show 2*C/A=2*(C/A) by ring,mul_assoc 2]
  exact hq.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))

theorem rateFromAverage {κ ε : ℝ} (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε ≤ 1)
    (h : Fin n → ℝ) (w : Time n → ℝ) (hw : random κ ε h w)
    (A : ℝ) (ha : 1 ≤ A) (hA : A ≤ κ) :
    log (κ/A)*log (1/ε) ≤ 4*C/A * ∫ u in (0:ℝ)..A, N h w u := by
  have hb := averageBound hk he he' h w hw A ha hA
  have h0 := one_div_pos.mpr (zero_lt_one.trans_le hk)
  have h₁ := zero_lt_one.trans_le ha
  have hd := one_div_le_one_div_of_le h₁ hA
  have hj := totalInt h w expense h0 hd (fun b => expenseInt b _ _)
  have hn := ae_mono (Measure.restrict_le_self (s:=Set.Icc (1/κ) (1/A))) (nonzeroAE h)
  have hh : ∀ t ∈ Set.uIcc (1/κ) (1/A), t ≠ 0 := by
    rw [Set.uIcc_of_le hd];exact fun _ ht => (h0.trans_le ht.1).ne'
  have hq := (intervalIntegral.integral_mono_ae_restrict hd
    ((intervalIntegral.intervalIntegrable_one_div hh continuousOn_id).const_mul (log (1/ε) / 2))
    hj (by
      filter_upwards [ae_restrict_mem measurableSet_Icc,hn] with t ht hne
      exact (sandwichAvg hk he he' h w hw t ⟨ht.1,ht.2.trans ((div_le_one h₁).mpr ha)⟩ hne).2)).trans hb
  rw [intervalIntegral.integral_const_mul, integral_one_div (fun h' => hh _ h' rfl),
    show 1/A / (1/κ) = κ/A by field_simp] at hq
  rw [show 4*C/A=2*(2*C/A) by ring]
  linarith

theorem quadraticAverage : QuadraticAverages := by
  refine ⟨4*C,mul_pos (by norm_num) CPos,?_⟩
  intro κ hk ε he he' n h w hw A ha hA
  refine ⟨?_,rateFromAverage hk he he' h w hw A ha hA⟩
  have hh := averageBound hk he he' h w hw A ha hA
  have hi : 0 ≤ ∫ u in (0:ℝ)..A, N h w u := by
    rw [← layerCake n h w hw.1 A (by linarith)]
    unfold prefixSum expectation
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hw.1.1 i)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
    exact le_min (le_max_right _ _) (by linarith)
  exact hh.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith [CPos]) (by linarith)) hi)
end Kernel
end
end Manuscript
