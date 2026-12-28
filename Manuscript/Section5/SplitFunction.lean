-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Convex.Deriv
import Manuscript.Section5.Concavity

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Sharp
open Filter Topology

def v (x : ℝ) := if x ≤ R₂ then 1 else d x

lemma below {x : ℝ} (h : x ≤ R₂) : ψ x = x := if_pos h
lemma above {x : ℝ} (h : R₂ ≤ x) : ψ x = R₂+f₀ x-f₀ R₂ := by
  rcases h.eq_or_lt with h|h
  · rw [← h,below le_rfl]; ring
  exact if_neg h.not_ge
lemma dv (x : ℝ) : HasDerivAt ψ (v x) x := by
  rcases lt_trichotomy x R₂ with h|h|h
  · rw [v,if_pos h.le]
    exact (hasDerivAt_id' x).congr_of_eventuallyEq
      ((gt_mem_nhds h).mono fun _ h' => below (le_of_lt h'))
  · subst x
    rw [v,if_pos le_rfl,← hasDerivWithinAt_univ,← Set.Iic_union_Ici (a:=R₂)]
    refine HasDerivWithinAt.union ?_ ?_
    · exact (hasDerivAt_id' _).hasDerivWithinAt.congr (fun t ht => below ht) (below le_rfl)
    rw [← d₂]
    exact (((df pos₂).const_add R₂).sub_const (f₀ R₂)).hasDerivWithinAt.congr
      (fun t ht => above ht) (above le_rfl)
  rw [v,if_neg h.not_ge]
  exact (((df (pos₂.trans h)).const_add R₂).sub_const (f₀ R₂)).congr_of_eventuallyEq
    ((lt_mem_nhds h).mono fun _ h' => above (le_of_lt h'))

lemma antiV : Antitone v := by
  intro x y h
  unfold v
  split_ifs with hy hx hx
  · exact le_rfl
  · exact (hx (h.trans hy)).elim
  · exact (dTail (lt_of_not_ge hy)).le
  exact dTailMono (le_of_not_ge hx) (le_of_not_ge hy) h

lemma ψMono : Monotone ψ := by
  apply monotone_of_deriv_nonneg (fun t => (dv t).differentiableAt)
  intro x
  rw [(dv x).deriv,v]
  split
  · norm_num
  · exact (dTailPos (le_of_not_ge ‹_›)).le

lemma ψSub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : ψ (x+y) ≤ ψ x + ψ y := by
  have h : Antitone (fun z => ψ (z+y) - ψ z) := by
    have ht (z : ℝ) : HasDerivAt (fun t => ψ (t+y) - ψ t) (v (z+y)-v z) z :=
      ((dv (z+y)).comp_add_const z y).sub (dv z)
    exact antitone_of_deriv_nonpos (fun z => (ht z).differentiableAt)
      fun z => (ht z).deriv ▸ sub_nonpos.mpr (antiV (le_add_of_nonneg_right hy))
  have hh := h hx
  simp only [zero_add,below pos₂.le,sub_zero] at hh
  linarith

lemma dg {x : ℝ} (hx : 0 < x) (h : x ≤ R₂) : HasDerivAt g (d x-1) x := by
  have h' := (df hx).sub (dv x)
  rw [v,if_pos h] at h'
  exact h'

lemma gFlat {x : ℝ} (hx : R₂ ≤ x) : g x = g R₂ := by
  rw [g,g,above hx,below le_rfl]
  ring

lemma gBalance : 2*g rho - g R₂ = 1 := by
  simp only [g,below big.le,below le_rfl,f₀,rho_r,four,
    show log R₂ = 2*log rho by rw [R₂,log_pow];norm_num]
  rw [R₂,rho_sq]
  ring

lemma splitLower {a b z : ℝ} (ha : 0 < a) (hb : 0 < b) (hz : z ≤ a+b+1) :
    (g a-g rho)+(g b-g rho)+(g R₂-g z) ≤ f₀ a+f₀ b-f₀ z := by
  have h := (ψMono hz).trans (ψSub (add_pos ha hb).le (by norm_num))
  rw [below (show 1 ≤ R₂ by linarith [big,rho_gt_two])] at h
  have h' := ψSub ha.le hb.le
  have h'' := gBalance
  unfold g at *
  linarith
end Sharp

end
end Manuscript
