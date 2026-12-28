-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.Four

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

lemma scale (h : zone D y) :
    1 ≤ y ∧ 1 < Y D y ∧ 0 < P D y ∧ 1 ≤ Λ D y ∧ 0 < eps D y ∧ eps D y ≤ 1 ∧
    √(Y D y) ≤ P D y/Λ D y ∧ eps D y*Y D y = P D y/Λ D y := by
  have hl : 1 ≤ Λ D y := by linarith [h.2.2.1]
  have hp := zero_lt_one.trans_le hl
  have hx : 0 < X y := exp_pos _
  refine ⟨h.1.2.1,h.1.1.1,div_pos hx hp,hl,by unfold eps;positivity,
    (div_le_one (by positivity)).mpr (one_le_pow₀ hl),?_,?_⟩
  · rw [P,le_div_iff₀ hp,le_div_iff₀ hp,mul_assoc,← sq]
    have hu := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl (by decide : (2:ℕ) ≤ 14))
      (sqrt_nonneg (Y D y))
    linarith only [hu,h.2.2.2,mul_nonneg (sqrt_nonneg (Y D y)) (pow_nonneg hp.le 14)]
  unfold eps Y P
  field_simp

lemma sizes (h : zone D y) (ho : ordinaryInput D y k j) :
    X y ≤ 6*D.b j ∧ 2*Λ D y ≤ D.b j ∧ 1 < D.b j ∧ D.b j ≤ Y D y ∧
      0 < ζ₀ y (Λ D y) ∧ ζ₀ y (Λ D y) ≤ D.b j/4 := by
  obtain ⟨_,hw,_,hl,_⟩ := scale h
  have hp := zero_lt_one.trans_le hl
  have hx : 0 < X y := exp_pos _
  have hr := Sharp.pos
  have hj := (div_pos hx (pow_pos hr 2)).trans ho.2.2.2
  have he : X y ≤ 6*D.b j := by
    linarith [ (div_lt_iff₀ (pow_pos hr 2)).mp ho.2.2.2,
      mul_le_mul_of_nonneg_left (by nlinarith [rho_sq] : rho^2 ≤ 6) hj.le]
  have h₁ : 1 ≤ √(Y D y) := Real.le_sqrt_of_sq_le (by linarith)
  have h₂ : Λ D y ≤ Λ D y^14 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ (14:ℕ))
  have hb : 2*Λ D y ≤ D.b j := by
    linarith [h.2.2.2,mul_le_mul h₁ h₂ hp.le (by positivity)]
  refine ⟨he,hb,by linarith,(le_abs_self _).trans (shortBound ho.2.2.1
    (mem_Ioc.mpr ⟨ho.1,le_rfl⟩)),by unfold ζ₀;positivity,?_⟩
  rw [ζ₀,div_le_iff₀ (by positivity)]
  have hh : 24 ≤ Λ D y^8 := by
    have ht : Λ D y ≤ Λ D y^8 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ (8:ℕ))
    linarith [h.2.2.1]
  linarith [mul_le_mul_of_nonneg_left hh hj.le]

lemma rampBounds (h : zone D y) (ho : ordinaryInput D y k j)
    (ha : valid a D y k j ζ s) (hi : i ∈ Ico k j) :
    D.b j/324 ≤ a.x i ∧ a.x i ≤ 36*Y D y ∧ 0 ≤ a.z i ∧ a.z i ≤ 36*Y D y ∧
    0 ≤ a.g i ∧ a.g i ≤ 1 ∧
    (D.b j)^2/(3000*Y D y) ≤ min (a.q i) (a.g i*a.z i-a.q i) := by
  have hw := zero_lt_one.trans h.1.1.1
  have hk := h.1.2.2.2.2.1
  have hj := zero_lt_one.trans (sizes h ho).2.2.1
  have hm := Join.shortMu hw (by linarith) ho.2.2.1
  let m := mu D y (Ioc k j)
  have he : exp m ≤ 9 := by
    apply (exp_le_exp.mpr hm).trans
    rw [show (2:ℝ)=1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  obtain ⟨hx,_,_,hu,hv,hg,hq,hpos⟩ := ha.2.2 i hi
  obtain ⟨hx',hz',hg'⟩ := hpos (fun i hi => by
    linarith [shortBound ho.2.2.1 hi,le_abs_self (D.b i)])
  rw [abs_of_nonneg hx',depth,exp_neg,← div_eq_mul_inv] at hu
  rw [abs_of_nonneg hx'] at hv
  have ht := hv.trans (mul_le_mul_of_nonneg_left he (by positivity))
  refine ⟨?_,by linarith,hz',by linarith,hg',(le_abs_self _).trans hg,le_trans ?_ hq⟩
  · apply le_trans _ hu
    rw [le_div_iff₀ (exp_pos _)]
    unfold m at he
    nlinarith
  rw [height,show -2*mu D y (Ioc k j) = -(m+m) by unfold m; ring,exp_neg,exp_add]
  field_simp
  nlinarith [exp_pos m]

end Four

end
end Manuscript
