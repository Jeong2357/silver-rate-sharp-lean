-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.MoreauSmooth

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Moreau
open Filter Topology
variable {d : ℕ} {φ : Space d → ℝ} {x y z w g h : Space d} {κ : ℝ}

def prox (ha : admissible φ) (x : Space d) := (existSupport ha x).choose
def gradient (κ : ℝ) (ha : admissible φ) (x : Space d) :=
  (1/κ) • x + (1-1/κ) • (x-prox ha x)

lemma spec (ha : admissible φ) (x : Space d) :
    supports φ (prox ha x) (x-prox ha x) := (existSupport ha x).choose_spec

lemma gradAt (ha : admissible φ) (x : Space d) :
    HasGradientAt (envelope κ φ) (gradient κ ha x) x := by
  have h₁ := (Reduction.quadratic_hasGradientAt (1/κ) x).hasFDerivAt
  have h₂ := (grad ha (spec ha x)).hasFDerivAt.const_mul (1-1/κ)
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert! h₁.add h₂ using 1
  · funext u
    change ‖u‖^2/(2*κ)+(1-1/κ)*value φ u = (1/κ/2)*‖u‖^2+(1-1/κ)*value φ u
    ring
  ext u
  change ⟪(1/κ) • x + (1-1/κ) • (x-prox ha x),u⟫_ℝ =
    ⟪(1/κ) • x,u⟫_ℝ+(1-1/κ)*⟪x-prox ha x,u⟫_ℝ
  rw [inner_add_left,real_inner_smul_left (x-prox ha x)]

lemma gradEq (ha : admissible φ) (hx : x = z+g) (hs : supports φ z g) :
    gradient κ ha x = g + (1/κ) • z := by
  have he : g = x-z := by rw [hx];abel
  have hh := lipschitz (spec ha x) (show supports φ z (x-z) by rwa [← he])
  rw [sub_self,norm_zero] at hh
  have ht := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  rw [gradient,ht,← he,hx]
  module

lemma coeff (hk : 1 ≤ κ) : 0 ≤ 1-1/κ :=
  sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hk)).mpr hk)

lemma gradLipschitz (ha : admissible φ) (hk : 1 ≤ κ) (x y : Space d) :
    ‖gradient κ ha x-gradient κ ha y‖ ≤ 1*‖x-y‖ := by
  have hh := lipschitz (spec ha x) (spec ha y)
  have hp := one_div_pos.mpr (zero_lt_one.trans_le hk)
  rw [gradient,gradient,add_sub_add_comm,← smul_sub,← smul_sub]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (coeff hk)]
  linarith [mul_le_mul_of_nonneg_left hh (coeff hk)]

def trial (ha : admissible φ) (hk : 1 ≤ κ) (u : Space d) : Trial 1 (1/κ) where
  d := d
  x := u
  o := 0
  f := envelope κ φ
  g := gradient κ ha
  reg := ⟨gradAt ha,gradLipschitz ha hk⟩
  cvx := by
    unfold strong
    convert! ConvexOn.smul (coeff hk) (convexVal ha) using 1
    funext x
    change ‖x‖^2/(2*κ)+(1-1/κ)*value φ x-1/κ/2*‖x‖^2=(1-1/κ)*value φ x
    ring
  opt x := by
    have hz : value φ 0 = 0 := by
      have h₀ : supports φ 0 (0-0) := by
        intro z
        simp [ha.2.1,ha.2.2 z]
      rw [valEq h₀,obj,ha.2.1];simp
    have hx : 0 ≤ value φ x := by
      rw [valEq (spec ha x),obj]
      exact add_nonneg (ha.2.2 _) (by positivity)
    have hp := zero_lt_one.trans_le hk
    change ‖(0:Space d)‖^2/(2*κ)+(1-1/κ)*value φ 0 ≤ ‖x‖^2/(2*κ)+(1-1/κ)*value φ x
    simp only [hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,mul_zero,add_zero]
    exact add_nonneg (by positivity) (mul_nonneg (coeff hk) hx)

lemma update (ha : admissible φ) (hx : x = z+g) (hs : supports φ z g) (u : ℝ) :
    x-u • gradient κ ha x = (1-u) • g+(1-u/κ) • z := by
  rw [gradEq ha hx hs,hx,one_div,div_eq_mul_inv]
  module

end Moreau

end
end Manuscript
