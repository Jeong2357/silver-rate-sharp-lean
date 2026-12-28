-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Corollary

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {n : ℕ}
lemma sumPositive (h : Fin n → ℝ) : 0 ≤ S h := sum_nonneg fun i _ => le_max_right _ _

lemma multiplierFloor (h : Fin n → ℝ) {s : ℝ} (hs : 0 < s) (hb : s*S h ≤ 1) :
    1-s*S h ≤ Reduction.quadraticMultiplier s (List.ofFn h) := by
  rw [Reduction.quadraticMultiplier,List.map_ofFn,Fin.prod_ofFn]
  have h₁ (I : Finset (Fin n)) : 0 ≤ ∑ i ∈ I, max (h i) 0 := sum_nonneg fun _ _ => le_max_right _ _
  have h₂ (I : Finset (Fin n)) : s*(∑ i ∈ I, max (h i) 0) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => le_max_right _ _)) hs.le) hb
  suffices ∀ I : Finset (Fin n), 1-s*(∑ i ∈ I, max (h i) 0) ≤ ∏ i ∈ I, (1-s*h i) from this univ
  intro I
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have hi' : s*max (h i) 0 ≤ 1 := by simpa using h₂ {i}
    rw [sum_insert hi,prod_insert hi]
    apply le_trans _ (mul_le_mul
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left (h i) 0) hs.le) 1) ih
      (sub_nonneg.mpr (h₂ I)) (by linarith [mul_le_mul_of_nonneg_left (le_max_left (h i) 0) hs.le]))
    linarith [mul_nonneg (mul_nonneg hs.le (le_max_right (h i) 0)) (mul_nonneg hs.le (h₁ I))]

theorem sumFloor : anytimeSum := by
  intro n _ h
  let s := 1/(2+2*S h)
  have hp := sumPositive h
  have hs : 0 < s := by unfold s;positivity
  have hs' : s ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ht : s*S h ≤ 1/2 := by
    rw [show s = _ from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)];linarith
  let u : Trial 1 0 := {
    d := 0
    f := fun x => (s/2)*‖x‖^2
    g := fun x => s • x
    x := EuclideanSpace.single 0 1
    o := 0
    reg := ⟨Reduction.quadratic_hasGradientAt s, fun x y => by
      rw [one_mul]; exact Reduction.quadratic_lipschitz s hs.le hs' x y⟩
    cvx := by simpa [strong] using (Reduction.quadratic_convex (V:=Space 0) s hs.le)
    opt := fun x => by simp;positivity }
  have hn : ‖u.x‖ = 1 := by change ‖(EuclideanSpace.single 0 1 : Space 0)‖ = 1; simp
  have he : iterate h u.g u.x n = Reduction.quadraticMultiplier s (List.ofFn h) • u.x := by
    rw [iterate,List.take_of_length_le (by simp)]
    exact Reduction.quadratic_iterate s _ _
  have hu : u.x ≠ u.o := norm_ne_zero_iff.mp (by rw [hn];norm_num)
  apply le_trans _ (show ENNReal.ofReal (ratio h u n) ≤ R 1 h false from
    le_iSup_of_le u (le_iSup_of_le hu le_rfl))
  apply ENNReal.ofReal_le_ofReal
  rw [ratio,he]
  change _ ≤ 2*(s/2*‖Reduction.quadraticMultiplier s (List.ofFn h) • u.x‖^2-s/2*‖(0:Space 0)‖^2)/
    (1*‖u.x-0‖^2)
  rw [norm_smul,Real.norm_eq_abs,sub_zero,hn,mul_one,sq_abs,norm_zero]
  have hv : 1/2 ≤ Reduction.quadraticMultiplier s (List.ofFn h) :=
    le_trans (by linarith) (multiplierFloor h hs (by linarith))
  have hh : 1/(8*(1+S h)) = s/4 := by unfold s;field_simp; ring
  rw [hh]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hv 2) hs.le]

end
end Manuscript
