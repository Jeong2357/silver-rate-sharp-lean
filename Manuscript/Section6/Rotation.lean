-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Planes

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Glue
variable {D : Data} {k j l m i u : ℕ} {a b c : Block}

variable {d e : ℕ} {p : Space d} {q : Space e}
abbrev Pair (d e : ℕ) := WithLp 2 (Space d × Space e)
def first (e : ℕ) : Space d →ₗᵢ[ℝ] Pair d e where
  toFun x := WithLp.toLp 2 (x,0)
  map_add' x y := by apply WithLp.ofLp_injective; change (x+y,(0:Space e)) = (x+y,0+0);simp
  map_smul' t x := by apply WithLp.ofLp_injective; change (t • x,(0:Space e)) = (t • x,t • (0:Space e));simp
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp

def rot (p : Space d) (q : Space e) (y : Space e) : Pair d e :=
  WithLp.toLp 2 ((⟪y,q⟫_ℝ/(‖p‖*‖q‖)) • p,y-(⟪y,q⟫_ℝ/‖q‖^2) • q)

def second (hp : p ≠ 0) (hq : q ≠ 0) : Space e →ₗᵢ[ℝ] Pair d e where
  toFun := rot p q
  map_add' x y := by
    apply WithLp.ofLp_injective
    change (rot p q (x+y)).ofLp = (rot p q x).ofLp + (rot p q y).ofLp
    simp [rot,inner_add_left,add_div,add_smul,Prod.mk_add_mk]
    abel
  map_smul' t x := by
    apply WithLp.ofLp_injective
    change (rot p q (t • x)).ofLp = t • (rot p q x).ofLp
    simp [rot,real_inner_smul_left,mul_div_assoc,smul_sub,smul_smul,Prod.smul_mk]
  norm_map' y := by
    have ha := norm_pos_iff.mpr hp
    have hb := norm_pos_iff.mpr hq
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖(⟪y,q⟫_ℝ/(‖p‖*‖q‖)) • p‖^2 + ‖y-(⟪y,q⟫_ℝ/‖q‖^2) • q‖^2 = _
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,norm_smul,Real.norm_eq_abs,
      Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs]
    field_simp
    <;> ring

lemma rotate (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ n : ℕ, ∃ T : Space d →ₗᵢ[ℝ] Space n, ∃ V : Space e →ₗᵢ[ℝ] Space n,
      T p = (‖p‖/‖q‖) • V q ∧
      ∀ x y, ⟪T x,V y⟫_ℝ = ⟪x,p⟫_ℝ*⟪y,q⟫_ℝ/(‖p‖*‖q‖) := by
  have ha := norm_pos_iff.mpr hp
  have hb := norm_pos_iff.mpr hq
  have he : first e p ≠ 0 := norm_ne_zero_iff.mp (by rw [LinearIsometry.norm_map];exact ha.ne')
  obtain ⟨n,⟨T⟩⟩ := Reduction.exists_euclidean_isometry he
  refine ⟨n,T.toLinearIsometry.comp (first e),T.toLinearIsometry.comp (second hp hq),?_,?_⟩
  · change T (first e p) = _ • T (second hp hq q)
    rw [← map_smul]
    apply congrArg T
    apply WithLp.ofLp_injective
    change (p,(0:Space e)) = ((‖p‖/‖q‖) • ((⟪q,q⟫_ℝ/(‖p‖*‖q‖)) • p),
      (‖p‖/‖q‖) • (q-(⟪q,q⟫_ℝ/‖q‖^2) • q))
    rw [real_inner_self_eq_norm_sq,div_self (by positivity),one_smul,sub_self,smul_zero,smul_smul,
      show ‖p‖/‖q‖*(‖q‖^2/(‖p‖*‖q‖)) = 1 by field_simp,one_smul]
  intro x y
  change ⟪T (first e x),T (second hp hq y)⟫_ℝ = _
  rw [T.inner_map_map,WithLp.prod_inner_apply]
  change ⟪x,(⟪y,q⟫_ℝ/(‖p‖*‖q‖)) • p⟫_ℝ+⟪(0:Space e),_⟫_ℝ = _
  rw [real_inner_smul_right,inner_zero_left];ring

end Glue

end
end Manuscript
