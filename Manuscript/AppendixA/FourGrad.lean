-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourJoin

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Four
open Join
variable {D : Data} {y B M s t ζ : ℝ} {i j k l w : ℕ}
variable {x g : ℕ → Plane} {a b : Line}

lemma gradDot (h : zone D y) (hx : planar D y k j x g) (hi : i ∈ Ico k j)
    (v : Plane) (hv : ∀ m, 0 ≤ v m) :
    ⟪v,g i⟫_ℝ ≤ ⟪v,planeGrad D.κ (x i) (g i)⟫_ℝ ∧
    ⟪v,planeGrad D.κ (x i) (g i)⟫_ℝ ≤ ‖v‖*1000000000 := by
  have hw := h.1.1.1
  have hk := h.1.1.2.2
  have hp : 0 < D.κ := by linarith
  constructor
  · have hu := innerPos (v:=x i-g i) hv (hx.2.1 i hi).1
    rw [inner_sub_right] at hu
    rw [planeGrad,inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_nonneg (show 0 ≤ 1/D.κ by positivity) hu]
  apply (real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  unfold planeGrad
  apply (norm_add_le _ _).trans
  have hs : 1/D.κ ≤ 1 := (div_le_one hp).mpr (by linarith)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    abs_of_nonneg (sub_nonneg.mpr hs)]
  have he : 1/D.κ*‖x i‖ ≤ 400 := by
    rw [one_div,inv_mul_le_iff₀ hp]
    linarith [(hx.2.1 _ hi).2.2.1]
  linarith [gradBound h hx hi,mul_nonneg (show 0 ≤ 1/D.κ by positivity) (norm_nonneg (g i))]

lemma telescope (h : zone D y) (hx : planar D y k j x g)
    (v : Plane) (hv : ∀ m, 0 ≤ v m) (hki : k ≤ i) (hij : i < j) :
    ⟪v,x i⟫_ℝ ≤ ⟪v,x k⟫_ℝ + ‖v‖*1000000000*(∑ u ∈ Ioc k i,max (-D.b u) 0) := by
  induction i,hki using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have hu := mem_Ico.mpr ⟨hi,show i<j by omega⟩
    obtain ⟨hl,hr⟩ := gradDot h hx hu v hv
    have hg := (innerPos hv (Arc.nonneg (hx.1.2.1 _ hu).2.1)).trans hl
    have hs := mul_le_mul (le_max_left (-D.b (i+1)) 0) hr hg (le_max_right _ _)
    rw [hx.1.2.2 (i+1) (mem_Ioo.mpr ⟨by omega,hij⟩),Nat.add_sub_cancel,
      inner_sub_right,real_inner_smul_right,sum_Ioc_succ_top hi]
    linarith only [ih (by omega),hs]

lemma beforeLarge (hx : planar D y k j x g) (hw : w ∈ Ioo k j) (hh : 1 < D.b w) :
    1 ≤ ‖g (w-1)‖ := by
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hw
  have hi : w-1 ∈ Ico k j := mem_Ico.mpr (by omega)
  have hn : x (w-1)-g (w-1) ≠ 0 := by
    intro he
    have hp := (hx.1.2.1 w (mem_Ico.mpr ⟨h₁.le,h₂⟩)).1 0
    have he' : x w = (1-D.b w) • x (w-1) := by
      rw [hx.1.2.2 w hw,planeGrad,← sub_eq_zero.mp he]
      module
    rw [he'] at hp
    exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh.le)
      ((hx.1.2.1 _ hi).1 0).le).not_gt hp
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hn)
  rw [one_mul]
  exact (hx.2.1 _ hi).2.1.trans (real_inner_le_norm _ _)

end Four

end
end Manuscript
