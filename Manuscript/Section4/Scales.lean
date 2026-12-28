-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.Jump

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma fourth {u : ℝ} (hu : 0 ≤ u) : (u^((1:ℝ)/4))^4 = u := by
  rw [← rpow_mul_natCast hu]
  norm_num

lemma minScale {D : Data} {y : ℝ} (hy : 0 < y) (hk : 0 < D.κ) :
    0 < Λ D y ∧ (Λ D y)^4 ≤ D.κ/X y := by
  have hx : 0 < X y := exp_pos y
  have hu := div_pos hk hx
  have hl : 0 < Λ D y := lt_min (by positivity) (rpow_pos_of_pos hu _)
  refine ⟨hl,?_⟩
  exact (pow_le_pow_left₀ hl.le (min_le_right _ _) 4).trans_eq (fourth hu.le)

lemma scaleInequalities {D : Data} {y : ℝ} (hy : 1 ≤ y) (hp : 0 < D.κ) :
    Y D y/D.κ ≤ (Λ D y)^(-3:ℤ) ∧ (Y D y)^2/D.κ ≤ P D y/Λ D y := by
  have hx : 0 < X y := exp_pos y
  obtain ⟨hl,h⟩ := minScale (D:=D) (zero_lt_one.trans_le hy) hp
  rw [le_div_iff₀ hx] at h
  unfold Y P
  rw [zpow_neg]
  constructor
  · field_simp
    linarith
  field_simp
  <;> linarith

theorem scaleBounds : scaleY := by
  intro B _
  refine ⟨1,le_rfl,1,le_rfl,?_⟩
  intro D hd y hy _
  have hp : 0 < D.κ := by linarith [hd.1]
  exact scaleInequalities hy hp

lemma lambdaFirst {D : Data} {y : ℝ} (hy : 0 < y) (h : y^32*X y ≤ D.κ) :
    Λ D y = y^8 := by
  have hx : 0 < X y := exp_pos y
  have hk : 0 < D.κ := lt_of_lt_of_le (by positivity) h
  have hr : 0 < D.κ/X y := div_pos hk hx
  apply min_eq_left
  by_contra! hn
  have ht := pow_lt_pow_left₀ hn (rpow_pos_of_pos hr _).le (by norm_num : (4:ℕ) ≠ 0)
  rw [fourth hr.le,← pow_mul,div_lt_iff₀ hx] at ht
  exact h.not_gt ht

theorem scaleCentral : lambdaStar := by
  intro D t ht hd y hy
  have hp := zero_lt_one.trans_le hy.1
  have h : y^32*X y ≤ D.H := by
    rw [← ht.2,mul_comm]
    exact mul_le_mul (exp_le_exp.mpr hy.2) (pow_le_pow_left₀ hp.le hy.2 _) (by positivity) (exp_pos _).le
  exact ⟨h,lambdaFirst hp (h.trans hd)⟩

open Filter Topology

lemma firstBranch : MonotoneOn (fun y : ℝ => X y / y^8) (Set.Ici 8) := by
  have hd (y : ℝ) (hy : y ∈ Set.Ici (8:ℝ)) :
      HasDerivAt (fun t : ℝ => X t/t^8) ((X y*y^8-X y*(8*y^7))/(y^8)^2) y := by
    have hp : 0 < y := lt_of_lt_of_le (by norm_num) hy
    have ht := (Real.hasDerivAt_exp y).div ((hasDerivAt_id' y).pow 8) (pow_ne_zero 8 hp.ne')
    norm_num at ht
    exact ht
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hh := interior_subset hx
  have h₁ : 8 ≤ x := hh
  have h₂ : 0 < x := by linarith
  rw [(hd x hh).deriv]
  refine div_nonneg (sub_nonneg.mpr ?_) (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  calc
    _ ≤ x*x^7 := by gcongr
    _ = _ := by ring

theorem increasingP : thresholdSwitch := by
  intro D hk x hx y hy hxy
  have ex : 0 < X x := exp_pos _
  have ey : 0 < X y := exp_pos _
  have h : X x ≤ X y := exp_le_exp.mpr hxy
  have h₁ : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have h₂ : 0 < y := h₁.trans_le hxy
  have hp := (minScale h₂ hk).1
  unfold P
  rcases le_total (x^8) ((D.κ/X x)^((1:ℝ)/4)) with h'|h'
  · rw [Λ,min_eq_left h']
    exact (firstBranch hx hy hxy).trans (div_le_div_of_nonneg_left ey.le hp (min_le_left _ _))
  rw [Λ,min_eq_right h']
  have ha : Λ D y ≤ (D.κ/X x)^((1:ℝ)/4) := (min_le_right _ _).trans
    (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hk.le ex h) (by norm_num))
  exact (div_le_div_of_nonneg_right h (hp.le.trans ha)).trans (div_le_div_of_nonneg_left ey.le hp ha)

end
end Manuscript
