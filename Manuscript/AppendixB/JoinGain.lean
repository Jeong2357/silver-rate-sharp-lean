-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.JoinFits

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Join
variable {D : Data} {k j i : ℕ} {y ζ s t : ℝ}
variable {a b : Line}

def zeta (L m A h : ℝ) := h/(2000*L*exp m^3*A)

lemma zetaBounds {L m A h W : ℝ} (hl : 1000 ≤ L) (hm : 0 ≤ m) (hA : 1 ≤ A)
    (hh : 0 < h) (hw : 0 < W) (hc : W ≤ 6*L*h) :
    0 < zeta L m A h ∧ zeta L m A h ≤ h/4 ∧
    5*exp m*zeta L m A h*A ≤ 1/36*h^2*exp (-2*m)/W ∧
    -4*(log L + m)-log A ≤ log (zeta L m A h/(8*W*exp m)) := by
  have hp : 0 < L := by linarith
  have ha : 0 < A := by linarith
  have he := one_le_exp_iff.mpr hm
  have hz : 0 < zeta L m A h := by unfold zeta; positivity
  refine ⟨hz,?_,?_,?_⟩
  · apply div_le_div_of_nonneg_left hh.le (by norm_num)
    have hh' : 1 ≤ exp m^3*A := one_le_mul_of_one_le_of_one_le (one_le_pow₀ he) hA
    linarith [mul_le_mul_of_nonneg_left hh' hp.le]
  · rw [show -2*m = -(m+m) by ring,exp_neg,exp_add]
    unfold zeta
    field_simp
    nlinarith
  rw [le_log_iff_exp_le (by positivity),exp_sub,exp_log ha,
    show -4*(log L+m) = -((4:ℕ)*(log L+m)) by norm_num,exp_neg,exp_nat_mul,exp_add,exp_log hp]
  unfold zeta
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (show 96000 ≤ L^2 by nlinarith) (mul_pos hp hh).le]

lemma gainBound (ha : valid a D y k j (-ζ) s) (hb : valid b D y k j ζ s)
    (hkj : k < j) (hj : 0 < D.b j) (hz : 0 < ζ) (hw : 0 < Y D y)
    (he : t^2*b.x k = a.x k) :
    log (ζ/(8*Y D y*exp (mu D y (Ioc k j)))) ≤ (join a b t).gain k j := by
  have hi := mem_Ico.mpr ⟨le_rfl,hkj⟩
  have h₁ := (ha.2.2 k hi).2.2.2.2.1
  have h₂ := (hb.2.2 k hi).2.2.2.2.1
  have hx : 0 < ‖(join a b t).x k‖ := norm_pos_iff.mpr (by
    intro h
    exact lineNe hj hkj ha (congrArg (fun u : Plane => u 0) h))
  apply log_le_log (by positivity)
  apply div_le_div₀ _ _ hx _
  · exact norm_nonneg _
  · dsimp only [join]
    have hs := normSq (a.x j) (t*b.x j)
    rw [ha.1,hb.1] at hs ⊢
    apply le_of_sq_le_sq _ (norm_nonneg _)
    erw [hs]; nlinarith [sq_nonneg (t*ζ)]
  dsimp only [join]
  have hs := normSq (a.x k) (t*b.x k)
  have h₃ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₃
  have h₄ := mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  rw [← abs_mul] at h₄
  have h₅ := (le_abs_self _).trans h₄
  have h₆ : (t*b.x k)^2 = a.x k*b.x k := by rw [← he]; ring
  have hp : 0 < 8*Y D y*exp (mu D y (Ioc k j)) := by positivity
  apply le_of_sq_le_sq _ hp.le
  erw [hs]
  linarith only [h₃,h₅,h₆,sq_nonneg (4*Y D y*exp (mu D y (Ioc k j)))]

end Join

end
end Manuscript
