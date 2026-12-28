-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.RampSigned

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Ramp
lemma muMono {D : Data} {y : ℝ} (hy : 0 < Y D y) {S T : Finset ℕ} (hst : S ⊆ T) :
    mu D y S ≤ mu D y T :=
  sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => add_nonneg
    (log_nonneg (le_add_of_nonneg_right (by positivity))) (le_max_left _ _))

theorem rampData {B M : ℝ} {D : Data} {y : ℝ}
    (hd : D.std B M) (hy : 32 ≤ y) (hh : y < log D.H) (hm : 16 ≤ M) :
    ∀ k j, k < j → j ≤ D.n →
  X y/rho^2 < D.b j → D.b j ≤ Y D y →
  ∃ s : ℝ, ∀ ζ : ℝ, |ζ| ≤ D.b j/4 → ∃ x z g q : ℕ → ℝ,
  let m := mu D y (Ioc k j)
  x j = ζ ∧ (if 0 < x k then (1:ℝ) else if x k < 0 then -1 else 0) = s ∧
  ∀ i ∈ Ico k j, x i = z i+g i ∧
    x (i+1) = (1-D.b (i+1))*g i+(1-D.b (i+1)/D.κ)*z i ∧
    (∀ l ∈ Ico k j, g i*z l ≤ g i*z i-q i+q l) ∧
    (1/36:ℝ)*D.b j*exp (-m) ≤ |x i| ∧ |x i| ≤ 4*Y D y*exp m ∧ |g i| ≤ 1 ∧
    (1/36:ℝ)*(D.b j)^2*exp (-2*m)/Y D y ≤ min (q i) (g i*z i-q i) ∧
    ((∀ l ∈ Ioc k j, D.b l < D.κ) → 0 ≤ x i ∧ 0 ≤ z i ∧ 0 ≤ g i) := by
  intro k j hkj hj hj' hb
  obtain ⟨hw,hk,ht⟩ := size hd hy hh hm hj'
  have hw' := zero_lt_one.trans_le hw
  have hp : 0 < D.b j/2 := by linarith
  have hb' : D.b j/2 ≤ Y D y := by linarith
  refine ⟨orient D k j,?_⟩
  intro ζ hz
  obtain ⟨v,hv⟩ := build hd hw' hk ht hb hz hkj hj
  refine ⟨coord D j ζ v,fun i => orient D i j*z (Y D y) (D.b j/2) (v i),
    fun i => orient D i j*g (Y D y) (D.b j/2) (v i),
    fun i => q (Y D y) (D.b j/2) (v i),by simp [coord],signEq hkj hv,?_⟩
  intro i hi
  have hi' := mem_Ico.mp hi
  have hx := hv.2.1 _ hi
  have ho := orientAbs D i j
  obtain ⟨ha,_,hg,hg',_,hu,_⟩ := base hw' hp hb' hx.le
  obtain ⟨he,hl⟩ := runBounds hd hw' hk ht hb hz hj hv hi
  have hm := exp_le_exp.mpr (muMono hw' (show Ioc i j ⊆ Ioc k j from Ioc_subset_Ioc_left hi'.1))
  have hl' := hl.trans (mul_le_mul_of_nonneg_right hm (le_min hp.le hx.le))
  dsimp only
  rw [coord,if_neg hi'.2.ne,abs_mul,ho,one_mul,abs_of_pos hx]
  refine ⟨by unfold z;ring,coordStep hd hw' hk ht hb hz hj hv hi,?_,?_,?_,?_,?_,?_⟩
  · intro l hl
    exact pair hw' hp hb' hx.le (hv.2.1 _ hl).le ho (orientAbs _ _ _)
  · rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    have h₁ := mul_le_mul_of_nonneg_left (min_le_right (D.b j/2) (v i))
      (exp_pos (mu D y (Ioc k j))).le
    linarith
  · linarith [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*Y D y)]
  · rw [abs_mul,ho,one_mul,abs_of_nonneg (ha.trans hg)]
    exact hg'
  · rw [mul_mul_mul_comm (orient D i j) _ (orient D i j),absParts ho,one_mul]
    exact le_trans (le_of_eq (by ring)) (bounds hw hp hb' hx.le hl')
  intro h
  rw [orientPos hi'.1 h,one_mul,one_mul,one_mul]
  unfold u at hu
  exact ⟨hx.le,by linarith [mul_nonneg (by positivity : 0 ≤ 2*Y D y) ha],ha.trans hg⟩
theorem ramp : RampTrajectory := by
  refine ⟨1/36,by norm_num,4,by norm_num,?_⟩
  intro B _
  exact ⟨32,by norm_num,16,by norm_num,fun _ hd _ hy hh => rampData hd hy hh le_rfl⟩

end Ramp

end
end Manuscript
