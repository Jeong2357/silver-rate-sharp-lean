-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.ArcSmall

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

open Filter Topology MeasureTheory
variable {κ a b c d t : ℝ} {u v : ℝ → Plane} {i : Fin 2}

def objective (x : Plane) (a : ℝ) (z : Plane) := ⟪x,z⟫_ℝ+(a-1)*‖z‖^2/2
lemma lineMaximum (h : ∀ s ∈ Set.Icc (0:ℝ) 1, s*a+s^2*b ≤ 0) : a ≤ 0 := by
  by_contra! hp
  let s := min 1 (a/(|b|+1))
  have hs : 0 < s := by unfold s;positivity
  have hh := h s ⟨hs.le,min_le_left ..⟩
  have hu : s*(|b|+1) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have hl : 0 < a+s*b := by linarith [mul_le_mul_of_nonneg_left (neg_le_abs b) hs.le]
  linarith [mul_pos hs hl]

lemma direction (hg : g ∈ K W) (hh : IsMaxOn (objective x a) (K W) g) {z : Plane}
    (hz : z ∈ K W) : ⟪x+(a-1) • g,z-g⟫_ℝ ≤ 0 := by
  apply lineMaximum (b:=(a-1)*‖z-g‖^2/2)
  intro s hs
  have he : g+s • (z-g) ∈ K W := by
    rw [show g+s • (z-g) = (1-s) • g + s • z by module]
    exact convexK W hg hz (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hu : objective x a (g+s • (z-g)) ≤ objective x a g := hh he
  unfold objective at hu
  rw [inner_add_right,real_inner_smul_right,← real_inner_self_eq_norm_sq,
    inner_add_left,inner_add_right,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm (z-g) g,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hu
  rw [inner_add_left,real_inner_smul_left,real_inner_comm (z-g) g]
  linarith only [hu]

lemma backwards (hw : 1 < W) (hk : 0 < κ) (ha : a < κ) (hx : positive x) :
    ∃ u : Plane, positive u ∧ x = u-a • velocity W κ u := by
  obtain ⟨g,hg,hh⟩ := (compactK hw).exists_isMaxOn ⟨0,zeroK hw⟩
    (f:=objective x a) (by unfold objective;fun_prop)
  let z := (1-a/κ)⁻¹ • (x+(a-1) • g)
  have hp := sub_pos.mpr ((div_lt_one hk).mpr ha)
  have he : proj W (g+z) g := by
    apply (supportIff hg).mpr
    intro u hu
    rw [add_sub_cancel_left]
    unfold z
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (direction hg hh hu)
  refine ⟨g+z,?_,?_⟩
  · intro i
    have h := nonneg hg i
    change 0 < g i+z i
    by_cases h₀ : 0 < g i+z i
    · exact h₀
    have hg' : g i = 0 := by
      by_contra hn
      let w : Plane := WithLp.toLp 2 (Function.update (fun j => g j) i 0)
      have hm : w ∈ K W := by
        apply down hw hg
        intro j
        by_cases hji : j = i <;> simp [w,hji,nonneg hg]
      have ht := (supportIff hg).mp he w hm
      rw [add_sub_cancel_left,dot] at ht
      have hi := h.lt_of_ne (Ne.symm hn)
      fin_cases i <;> simp [w] at ht hn h h₀ hi <;> nlinarith
    change 0 < g i+(1-a/κ)⁻¹*(x i+(a-1)*g i)
    rw [hg',mul_zero,add_zero,zero_add]
    exact mul_pos (inv_pos.mpr hp) (hx i)
  rw [velocity,footEq hw he,planeGrad]
  have hh' : (1-a/κ) • z = x+(a-1) • g := smul_inv_smul₀ hp.ne' _
  rw [div_eq_mul_inv] at hh'
  simp only [one_div]
  linear_combination (norm := module) -hh'

end Arc

end
end Manuscript
