-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.MeanLog

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open MeasureTheory Filter

def logList (l : List ℝ) (t : ℝ) := (l.map fun b => log (1-t*b)).sum

lemma listLogLower {a C : ℝ} (ha : a < 1) (hc : ∀ u, -C ≤ logAvg a u) (l : List ℝ) :
    IntervalIntegrable (logList l) volume a 1 ∧
    -C*l.length*(1-a) ≤ ∫ t in a..1, logList l t := by
  induction l with
  | nil => rw [show logList [] = fun _ => 0 by ext; simp [logList]]; simp
  | cons b l ih =>
    have hh := Kernel.affineLog b a 1
    rw [show logList (b::l) = fun t => log (1-t*b)+logList l t by ext; simp [logList]]
    refine ⟨hh.add ih.1,?_⟩
    rw [intervalIntegral.integral_add hh ih.1,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith [(le_div_iff₀ (sub_pos.mpr ha)).mp (hc b),ih.2]

lemma smallRate {k : ℝ} (hk : 1 < k) :
    ∃ B > 0, ∀ κ ≥ k, κ ≤ 2 → ∀ ε > 0, ε ≤ 1 → ∀ n : ℕ,
    ∀ (h : Fin n → ℝ) (w : Time n → ℝ), random κ ε h w →
    κ^r*log (1/ε) ≤ B*n := by
  let a := 1/k
  have ha : 0 < a := one_div_pos.mpr (by linarith)
  have ha' : a < 1 := (div_lt_one (by linarith : 0 < k)).mpr hk
  obtain ⟨b,hb⟩ := (logAvgCont ha ha').exists_forall_le (logAvgInf ha ha')
  let C := |logAvg a b|+1
  have hC : 0 < C := by unfold C;positivity
  have hc (u : ℝ) : -C ≤ logAvg a u := by
    unfold C;linarith [neg_abs_le (logAvg a b),hb u]
  refine ⟨2^r*(2*C),by positivity,?_⟩
  intro κ hk' hk₂ ε he he' n h w hw
  let l := fun i : Time n => (List.ofFn h).take i.val
  have hi (i : Time n) (_ : i ∈ univ) :=
    (listLogLower ha' hc (l i)).1.const_mul (w i)
  have ht : IntervalIntegrable (fun t => ∑ i, w i*logList (l i) t) volume a 1 := by
    simpa only [sum_fn] using! IntervalIntegrable.sum univ hi
  have hf : ∀ᵐ t ∂volume.restrict (Set.Icc a 1), (∑ i, w i*logList (l i) t) ≤ -log (1/ε)/2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (Kernel.nonzeroAE h)] with t ht hn
    obtain ⟨ha₁,hb₁,hc₁⟩ := Reduction.jensenChain (by linarith : 1 ≤ κ) he hw t
      ⟨(one_div_le_one_div_of_le (by linarith) hk').trans ht.1,ht.2⟩ hn
    simpa only [log_abs,prefixSum,expectation,l,logList] using ha₁.le.trans (hb₁.trans hc₁)
  have hu := intervalIntegral.integral_mono_ae_restrict ha'.le ht intervalIntegrable_const hf
  rw [intervalIntegral.integral_finsetSum hi,intervalIntegral.integral_const,smul_eq_mul] at hu
  simp_rw [intervalIntegral.integral_const_mul] at hu
  have hd : -C*n*(1-a) ≤ (1-a)*(-log (1/ε)/2) := by
    apply le_trans _ hu
    conv_lhs => rw [← one_mul (-C*n*(1-a))]; lhs; rw [← hw.1.2]
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw.1.1 i)
    apply le_trans _ (listLogLower ha' hc (l i)).2
    have hl : ((l i).length:ℝ) ≤ n := by
      exact_mod_cast (show (l i).length ≤ n by simp [l])
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr hC.le)) (sub_nonneg.mpr ha'.le)
  have ho : log (1/ε) ≤ 2*C*n := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ha')
    linarith only [hd]
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left ho (rpow_pos_of_pos (by linarith : 0 < κ) r).le).trans
    (mul_le_mul_of_nonneg_right (rpow_le_rpow (by linarith) hk₂ r_pos.le) (by positivity))

end
end Manuscript
