-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Reduction
import Manuscript.AppendixB.Selection
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

-- Adapted from SilverAudit/WorstCaseBasics.lean, v1.0.0,
-- Yechan Jeong and Youngjoon Hong.

namespace Manuscript.Reduction
open Set
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem quadratic_hasGradientAt (s : ℝ) (x : V) :
    HasGradientAt (fun y : V => (s/2)*‖y‖^2) (s • x) x := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  have he : (s/2) • (2 • innerSL ℝ x)=InnerProductSpace.toDual ℝ V (s • x) := by
    ext y
    simp only [smul_apply,InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply,smul_eq_mul]
    rw [real_inner_smul_left]
    ring
  simpa only [he] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (s/2)

omit [CompleteSpace V] in
theorem quadratic_convex (s : ℝ) (hs : 0 ≤ s) :
    ConvexOn ℝ univ (fun y : V => (s/2)*‖y‖^2) :=
  ((convexOn_norm convex_univ).pow (fun _ _ => norm_nonneg _) 2).smul (by positivity)

omit [CompleteSpace V] in
theorem quadratic_lipschitz (s : ℝ) (hs : 0 ≤ s) (hs1 : s ≤ 1) (x y : V) :
    ‖s • x-s • y‖ ≤ ‖x-y‖ := by
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs]
  exact mul_le_of_le_one_left (norm_nonneg _) hs1

def quadraticMultiplier (s : ℝ) (h : List ℝ) : ℝ :=
  (h.map (fun a => 1 - s*a)).prod

theorem quadratic_iterate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (s : ℝ) (h : List ℝ) (x : V) :
    iterate h (fun y => s • y) x = quadraticMultiplier s h • x := by
  induction h generalizing x with
  | nil => simp [quadraticMultiplier,iterate]
  | cons a h ih =>
    rw [iterate_cons, ih]
    simp only [quadraticMultiplier, List.map_cons, List.prod_cons]
    module

def quadraticInstance (κ s : ℝ) (hs : 1/κ ≤ s) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : Instance κ where
  dimension := 0
  f := fun x => (s/2)*‖x‖^2
  g := fun x => s • x
  admissible := {
    strong_convex := by
      convert quadratic_convex (V := Space 0) (s-1/κ) (sub_nonneg.mpr hs) using 1
      funext x
      ring
    gradient := quadratic_hasGradientAt s
    smooth := quadratic_lipschitz s hs0 hs1
  }
  start := EuclideanSpace.single 0 1
  minimizer := 0
  minimal := by intro x; simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]; positivity
  distinct := by
    intro he
    have hn := congrArg norm he
    simp at hn

open Real Finset
lemma quadratic_random {κ ε t : ℝ} {n : ℕ} {h : Fin n → ℝ} {w : Time n → ℝ}
    (hk : 1 ≤ κ) (H : random κ ε h w) (ht : t ∈ Set.Icc (1/κ) 1) :
    expectation w (fun i => quadraticMultiplier t ((List.ofFn h).take i.val)^2) ≤ ε := by
  have ht' := (one_div_pos.mpr (zero_lt_one.trans_le hk)).le.trans ht.1
  let u := quadraticInstance κ t ht.1 ht' ht.2
  have he (i : Time n) : distSq h (toTrial u) i.val =
      quadraticMultiplier t ((List.ofFn h).take i.val)^2 := by
    change ‖iterate _ (fun y : Space 0 => t • y) (EuclideanSpace.single 0 1)-0‖^2 = _
    rw [quadratic_iterate]
    simp [norm_smul,Real.norm_eq_abs,sq_abs]
  have hu := H.2 (toTrial u)
  simp only [he, show ‖(toTrial u).x-(toTrial u).o‖^2 = 1 by
    change ‖(EuclideanSpace.single 0 1 : Space 0)-0‖^2 = 1; simp,mul_one] at hu
  exact hu

lemma logWord (l : List ℝ) (t : ℝ) (ht : ∀ b ∈ l, 1-t*b ≠ 0) :
    quadraticMultiplier t l ≠ 0 ∧
    (l.map fun b => log |1-t*b|).sum = log |quadraticMultiplier t l| := by
  induction l with
  | nil => simp [quadraticMultiplier]
  | cons b l ih =>
    obtain ⟨hn,he⟩ := ih (fun a ha => ht a (by simp [ha]))
    have hb := ht b (by simp)
    rw [show quadraticMultiplier t (b::l) = (1-t*b)*quadraticMultiplier t l from rfl]
    exact ⟨mul_ne_zero hb hn,by rw [List.map_cons,List.sum_cons,he,abs_mul,
      log_mul (abs_ne_zero.mpr hb) (abs_ne_zero.mpr hn)]⟩

end
end Manuscript.Reduction
