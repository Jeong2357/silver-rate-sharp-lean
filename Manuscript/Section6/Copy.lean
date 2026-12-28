-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Rotation

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Glue
variable {D : Data} {k j l m i u : ℕ} {a b c : Block}

variable {d : ℕ} {T : Space a.dim →ₗᵢ[ℝ] Space d} {V : Space b.dim →ₗᵢ[ℝ] Space d} {t : ℝ}

structure Patch (d : ℕ) where
  x : ℕ → Space d
  z : ℕ → Space d
  g : ℕ → Space d
  q : ℕ → ℝ

def Patch.bl (p : Patch d) : Block := ⟨d,p.x,p.z,p.g,p.q⟩

def copy (a : Block) (T : Space a.dim →ₗᵢ[ℝ] Space d) (t : ℝ) : Patch d :=
  ⟨fun i => t • T (a.x i),fun i => t • T (a.z i),fun i => t • T (a.g i),fun i => t^2*a.q i⟩

lemma dualCopy (a : Block) (T : Space a.dim →ₗᵢ[ℝ] Space d) (t : ℝ) (i : ℕ) :
    (copy a T t).bl.dual i = t^2*a.dual i := by
  change ⟪t • T (a.g i), t • T (a.z i)⟫_ℝ-t^2*a.q i = _
  rw [real_inner_smul_left,real_inner_smul_right,T.inner_map_map,Block.dual]
  ring

lemma copyOK (ha : a.ok D k j) (ht : 0 < t) (T : Space a.dim →ₗᵢ[ℝ] Space d) :
    (copy a T t).bl.ok D k j := by
  have hh (i : ℕ) (hi : a.x i ≠ 0) : t • T (a.x i) ≠ 0 :=
    smul_ne_zero ht.ne' (norm_ne_zero_iff.mp (by rw [T.norm_map];exact norm_ne_zero_iff.mpr hi))
  refine ⟨ha.1,ha.2.1,hh k ha.2.2.1,hh j ha.2.2.2.1,?_⟩
  intro i hi
  obtain ⟨hx,hq,hd,hu,hw⟩ := ha.2.2.2.2 i hi
  rw [dualCopy]
  refine ⟨?_,mul_nonneg (sq_nonneg t) hq,mul_nonneg (sq_nonneg t) hd,?_,?_⟩
  · change t • T (a.x i) = t • T (a.z i) + t • T (a.g i)
    rw [hx,map_add,smul_add]
  · change t • T (a.x (i+1)) = _ • t • T (a.g i) + _ • t • T (a.z i)
    rw [hu,map_add,map_smul,map_smul,smul_add,smul_comm t (1-D.b _),smul_comm t (1-D.b _ / _)]
    rfl
  intro u hu'
  change ⟪t • T (a.g i),t • T (a.z u)⟫_ℝ ≤ t^2*a.dual i+t^2*a.q u
  rw [real_inner_smul_left,real_inner_smul_right,T.inner_map_map]
  linarith [mul_le_mul_of_nonneg_left (hw u hu') (sq_nonneg t)]

lemma fitCopy (ha : fits k j l a b) (T : Space a.dim →ₗᵢ[ℝ] Space d)
    {e : ℕ} (V : Space b.dim →ₗᵢ[ℝ] Space e) (t s : ℝ) :
    fits k j l (copy a T t).bl (copy b V s).bl := by
  intro i hi u hu
  rw [dualCopy,dualCopy]
  obtain ⟨h₁,h₂⟩ := ha i hi u hu
  change ⟪t • T (a.z i),t • T (a.x j)⟫_ℝ * ⟪s • V (b.g u),s • V (b.x j)⟫_ℝ ≤ ‖s • V (b.x j)‖^2*(t^2*a.q i)+‖t • T (a.x j)‖^2*(s^2*b.dual u) ∧
    ⟪t • T (a.g i),t • T (a.x j)⟫_ℝ * ⟪s • V (b.z u),s • V (b.x j)⟫_ℝ ≤ ‖s • V (b.x j)‖^2*(t^2*a.dual i)+‖t • T (a.x j)‖^2*(s^2*b.q u)
  simp only [real_inner_smul_left,real_inner_smul_right,
    LinearIsometry.inner_map_map,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,LinearIsometry.norm_map]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ t^2*s^2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ t^2*s^2 by positivity)]

end Glue

end
end Manuscript
