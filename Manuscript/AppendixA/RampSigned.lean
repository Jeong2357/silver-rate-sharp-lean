-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.RampHeight

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Ramp
variable {D : Data} {y ζ : ℝ} {k j i : ℕ} {v : ℕ → ℝ}
def coord (D : Data) (j : ℕ) (ζ : ℝ) (v : ℕ → ℝ) (i : ℕ) :=
  if i = j then ζ else orient D i j * v i

lemma signEq (hkj : k < j) (hr : run D y k j ζ v) :
    (if 0 < coord D j ζ v k then (1:ℝ) else if coord D j ζ v k < 0 then -1 else 0) =
    orient D k j := by
  have hv := hr.2.1 k (mem_Ico.mpr ⟨le_rfl,hkj⟩)
  rw [coord,if_neg hkj.ne]
  have h := orientAbs D k j
  rcases le_total 0 (orient D k j) with he|he
  · rw [abs_of_nonneg he] at h
    simp [h,hv]
  rw [abs_of_nonpos he] at h
  rw [show orient D k j = -1 by linarith,neg_one_mul,if_neg (by linarith),if_pos (by linarith)]

lemma coordStep {B M : ℝ} (hd : D.std B M) (hy : 0 < Y D y) (hk : 8*Y D y ≤ D.κ)
    (hh : 4 ≤ D.b j) (hb : D.b j ≤ Y D y) (hz : |ζ| ≤ D.b j/4)
    (hj : j ≤ D.n) (hr : run D y k j ζ v) (hi : i ∈ Ico k j) :
    coord D j ζ v (i+1) =
      (1-D.b (i+1))*(orient D i j*g (Y D y) (D.b j/2) (v i))+
      (1-D.b (i+1)/D.κ)*(orient D i j*z (Y D y) (D.b j/2) (v i)) := by
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  by_cases h : i+1 = j
  · subst j
    have ho : orient D i (i+1) = 1 := by
      have hh' : Ioo i (i+1) = ∅ := by ext; simp
      simp [orient,hh']
    have hs := hr.1
    rw [Nat.add_sub_cancel] at hs
    rw [coord,if_pos rfl,ho,hs,z,large hy (by linarith) (by linarith) (startBounds hh hb hk hz).1]
    have hn := nonHit hd (i:=i+1) (mem_Icc.mpr ⟨by omega,hj⟩)
    unfold start
    field_simp
    <;> ring
  have hs := hr.2.2 i (mem_Ico.mpr ⟨hi₁,by omega⟩)
  rw [coord,if_neg h,orientEq D (by omega : i+1 < j),← hs]
  unfold step
  ring

lemma size {B M : ℝ} (hd : D.std B M) (hy : 32 ≤ y) (hh : y < log D.H) (hm : 16 ≤ M)
    (hj : X y/rho^2 < D.b j) :
    1 ≤ Y D y ∧ 8*Y D y ≤ D.κ ∧ 4 ≤ D.b j := by
  obtain ⟨hl,_,_⟩ := sizeLambda hd.2.2.1 hd.2.1 (hm.trans hd.2.2.2.2.1.2.1) (by linarith) hh
  have hx : 33 ≤ X y := by unfold X; linarith [add_one_le_exp y]
  have hp : 0 < X y := exp_pos _
  have hk : 0 < D.κ := by linarith [hd.1]
  have he := (le_div_iff₀ hp).mp (minScale (D:=D) (by linarith : 0 < y) hk).2
  have hq : 8 ≤ Λ D y ^ 3 := by
    exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 3)
  have h₁ : 1 ≤ Y D y := by unfold Y; nlinarith
  refine ⟨h₁,?_,?_⟩
  · have h₂ := mul_le_mul_of_nonneg_right hq (zero_le_one.trans h₁)
    unfold Y at *
    linarith
  have hρ : rho ≤ 3 := by nlinarith [rho_gt_two,rho_sq]
  rw [div_lt_iff₀ (by have := rho_gt_two; positivity)] at hj
  by_contra! ha
  nlinarith [rho_sq,mul_le_mul_of_nonneg_right ha.le (sq_nonneg rho)]
end Ramp

end
end Manuscript
