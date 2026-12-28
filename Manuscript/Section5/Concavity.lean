-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Manuscript.Section4.Core

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Sharp
def φ (u : ℝ) := gamma*r*u^(1-r) - u
def d (x : ℝ) := φ (1/x)
def R₂ := rho^2
def ψ (x : ℝ) := if x ≤ R₂ then x else R₂ + f₀ x - f₀ R₂
def g (x : ℝ) := f₀ x - ψ x

lemma pos : 0 < rho := by linarith [rho_gt_two]
lemma big : rho < R₂ := by rw [R₂,rho_sq]; linarith [pos]
lemma pos₂ : 0 < R₂ := pos.trans big
lemma four : R₂^r = 4 := by
  rw [R₂, ← Real.rpow_natCast_mul pos.le, mul_comm, Real.rpow_mul_natCast pos.le,rho_r]
  norm_num

lemma d_eq {x : ℝ} (hx : 0 < x) : d x = (gamma*r*x^r-1)/x := by
  unfold d φ
  rw [one_div, inv_rpow hx.le,rpow_sub hx, rpow_one,inv_div]
  ring

lemma df {x : ℝ} (hx : 0 < x) : HasDerivAt f₀ (d x) x := by
  have h := (((hasDerivAt_id' x).rpow_const (p:=r) (.inl hx.ne')).const_mul gamma).sub
    ((hasDerivAt_id' x).log hx.ne')
  rw [show d x = gamma * (1*r*x^(r-1)) - 1/x by rw [d_eq hx,rpow_sub_one hx.ne']; ring]
  exact h

lemma d₁ : d rho = 1 := by
  rw [d_eq pos,rho_r,gamma_r,div_eq_iff pos.ne']
  ring
lemma d₂ : d R₂ = 1 := by
  rw [d_eq pos₂,four,gamma_r,div_eq_iff pos₂.ne',R₂,rho_sq]
  ring

lemma phiStrict : StrictConcaveOn ℝ (Set.Ici 0) φ := by
  refine ⟨convex_Ici _,?_⟩
  intro x hx y hy hn a b ha hb hab
  have h := (strictConcaveOn_rpow (sub_pos.mpr r_lt_one)
    (show 1-r<1 by linarith [r_pos])).2 hx hy hn ha hb hab
  simp only [φ,smul_eq_mul] at h ⊢
  linarith only [mul_lt_mul_of_pos_left h (mul_pos gamma_pos r_pos)]

lemma dChord {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hyz : y < z) :
    (y-x)*z*(d z-d y) < (z-y)*x*(d y-d x) := by
  have hy := hx.trans hxy
  have hz := hy.trans hyz
  have h₁ := one_div_lt_one_div_of_lt hx hxy
  have h₂ := one_div_lt_one_div_of_lt hy hyz
  have h := phiStrict.slope_anti_adjacent (one_div_nonneg.mpr hz.le)
    (one_div_nonneg.mpr hx.le) h₂ h₁
  rw [div_lt_div_iff₀ (sub_pos.mpr h₁) (sub_pos.mpr h₂)] at h
  change (d x-d y)*(1/y-1/z)<(d y-d z)*(1/x-1/y) at h
  field_simp at h
  linarith

lemma dMid {x : ℝ} (h : rho < x) (hx : x < R₂) : 1 < d x := by
  have ht := dChord pos h hx
  rw [d₁,d₂] at ht
  by_contra! hn
  exact (not_le.mpr ht) (le_trans
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos (sub_pos.mpr hx) pos).le (sub_nonpos.mpr hn))
    (mul_nonneg (mul_pos (sub_pos.mpr h) pos₂).le (sub_nonneg.mpr hn)))

lemma dTail {x : ℝ} (hx : R₂ < x) : d x < 1 := by
  have ht := dChord pos big hx
  rw [d₁,d₂,sub_self,mul_zero] at ht
  exact sub_neg.mp (neg_of_mul_neg_right ht (mul_pos (sub_pos.mpr big) (pos₂.trans hx)).le)

lemma dTailMono : AntitoneOn d (Set.Ici R₂) := by
  intro x hx y _ h
  rcases h.eq_or_lt with h|h
  · rw [h]
  rcases (show R₂ ≤ x from hx).eq_or_lt with h'|h'
  · rw [← h',d₂]
    exact (dTail (h' ▸ h)).le
  have ht := dChord pos₂ h' h
  rw [d₂] at ht
  exact le_of_lt (sub_neg.mp (neg_of_mul_neg_right (ht.trans_le
    (mul_nonpos_of_nonneg_of_nonpos (mul_pos (sub_pos.mpr h) pos₂).le
      (sub_nonpos.mpr (dTail h').le))) (mul_pos (sub_pos.mpr h') (pos₂.trans (h'.trans h))).le))

lemma dTailPos {x : ℝ} (hx : R₂ ≤ x) : 0 < d x := by
  rw [d_eq (pos₂.trans_le hx)]
  apply div_pos _ (pos₂.trans_le hx)
  have h := rpow_le_rpow pos₂.le hx r_pos.le
  rw [four] at h
  rw [gamma_r]
  nlinarith [pos]
end Sharp

end
end Manuscript
