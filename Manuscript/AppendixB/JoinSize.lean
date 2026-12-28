-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.ShortMu

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Join
variable {D : Data} {k j i : ℕ} {y ζ s t : ℝ}
variable {a b : Line}

lemma sizeLine {u : ℝ} (ha : valid a D y k j u s) (hw : 1 ≤ Y D y) (hi : i ∈ Ico k j) :
    |a.z i| ≤ 5*Y D y*exp (mu D y (Ioc k j)) ∧ |a.g i| ≤ 1 := by
  obtain ⟨h,_,_,_,hx,hg,_⟩ := ha.2.2 i hi
  have he := one_le_exp_iff.mpr (muNonneg (zero_lt_one.trans_le hw) (Ioc k j))
  refine ⟨?_,hg⟩
  rw [show a.z i = a.x i-a.g i by linarith]
  apply (abs_sub _ _).trans
  nlinarith

lemma depthBound (hw : 1 ≤ Y D y) (hl : 1000 ≤ Λ D y) (hj : X y/rho^2 < D.b j) :
    5*Y D y*exp (mu D y (Ioc k j)) ≤
      1080*Λ D y*exp (mu D y (Ioc k j))^2*depth D y k j := by
  unfold depth
  rw [exp_neg]
  have he := exp_pos (mu D y (Ioc k j))
  field_simp
  linarith [scaleStep (by linarith : 0 < Λ D y) hj]

lemma control {A u : ℝ} (ha : valid a D y k j u s) (hw : 1 ≤ Y D y) (hkj : k < j)
    (hi : i ∈ Ico k j) (hA : 0 ≤ A)
    (he : 5*Y D y*exp (mu D y (Ioc k j)) ≤ A*depth D y k j) :
    |a.z i*a.x k| ≤ A*a.x k^2 ∧ |a.g i*a.x k| ≤ A/Y D y*a.x k^2 := by
  have hy := zero_lt_one.trans_le hw
  obtain ⟨hz,hg⟩ := sizeLine ha hw hi
  have h₁ := he.trans (mul_le_mul_of_nonneg_left
    (ha.2.2 _ (mem_Ico.mpr ⟨le_rfl,hkj⟩)).2.2.2.1 hA)
  have h₂ : |a.g i| ≤ A/Y D y*|a.x k| := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hy]
    have h₃ := one_le_exp_iff.mpr (muNonneg hy (Ioc k j))
    nlinarith
  rw [abs_mul,abs_mul,← sq_abs (a.x k),sq,← mul_assoc,← mul_assoc (A/Y D y)]
  exact ⟨mul_le_mul_of_nonneg_right (hz.trans h₁) (abs_nonneg _),
    mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)⟩

lemma absolute {A : ℝ} (ha : valid a D y k j (-ζ) s) (hb : valid b D y k j ζ s) (t : ℝ)
    (hw : 1 ≤ Y D y) (hkj : k < j) (hA : 0 ≤ A)
    (he : 5*Y D y*exp (mu D y (Ioc k j)) ≤ A*depth D y k j) :
    (join a b t).absolute D y A k j := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := control ha hw hkj hi hA he
  obtain ⟨h₃,h₄⟩ := control hb hw hkj hi hA he
  rw [← div_mul_eq_mul_div]
  exact ⟨combineBound t h₁ h₃,combineBound t h₂ h₄⟩

lemma powerCost {L E : ℝ} (hl : 1000 ≤ L) (he : 1 ≤ E) :
    1080*L*E^2 ≤ (L*E)^6 ∧ (E ≤ 9 → 1080*L*E^2 ≤ L^6) := by
  have h₁ : 1080*9^2 ≤ L^5 :=
    (by norm_num : (1080:ℝ)*9^2 ≤ 1000^5).trans (pow_le_pow_left₀ (by norm_num) hl 5)
  have h₂ : 0 ≤ L := by linarith
  constructor
  · rw [mul_pow]
    have h₃ : 1080*L ≤ L^6 := by nlinarith [mul_le_mul_of_nonneg_right h₁ h₂]
    exact mul_le_mul h₃ (pow_le_pow_right₀ he (by decide)) (sq_nonneg _) (by positivity)
  intro h
  have h₄ : 1080*E^2 ≤ L^5 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h₄ h₂]

end Join

end
end Manuscript
