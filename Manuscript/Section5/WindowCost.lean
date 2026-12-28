-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.WindowExp

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

def chargeAt (D : Data) (v : ℕ) := (log (D.b v))^(-(8*r))+(D.b v/D.κ)^(r/4)

lemma paid (hk : 0 < D.κ) (hp : 0 < D.b v) (hl : 0 < log (D.b v)) :
    0 ≤ chargeAt D v ∧ (P D (log (D.b v)))^r ≤ (D.b v)^r*chargeAt D v := by
  have h₁ : 0 < Λ D (log (D.b v)) := (minScale hl hk).1
  have he : X (log (D.b v)) = D.b v := exp_log hp
  unfold chargeAt
  refine ⟨by positivity,?_⟩
  rw [P,he,div_rpow hp.le h₁.le,div_eq_mul_inv,← rpow_neg h₁.le]
  apply mul_le_mul_of_nonneg_left _ (rpow_pos_of_pos hp r).le
  rw [Λ,he]
  rcases le_total ((log (D.b v))^8) ((D.κ/D.b v)^((1:ℝ)/4)) with ha|ha
  · rw [min_eq_left ha,← rpow_natCast_mul hl.le]
    push_cast
    rw [mul_neg]
    exact le_add_of_nonneg_right (by positivity)
  rw [min_eq_right ha,← rpow_mul (by positivity),show (1:ℝ)/4*(-r)=-(r/4) by ring,
    rpow_neg (by positivity),← inv_rpow (by positivity),inv_div]
  exact le_add_of_nonneg_left (by positivity)

theorem payment : ∃ A > 0, ∀ B > 0, ∀ M > 0, ∀ D : Data, D.std B M → ∀ s ≥ (1:ℝ),
    s ≤ log D.H → weight D s (log D.H) (chargeAt D) ≤
      A*D.mass*(s^(1-8*r)+(D.H/D.κ)^(r/4)) := by
  obtain ⟨C,hC,hu⟩ := unitMass
  have hr : 0 < r/4 := by linarith [r_pos]
  have hg := growthPos hr
  refine ⟨2*C+growth (r/4)*exp (r/4)*C,by positivity,?_⟩
  intro B hB M hM D hd s hs h
  have he := fun y hy => (hu B hB M hM D hd y hy).1.trans (hu B hB M hM D hd y hy).2
  have h₁ := powerWeight hd hC he (show 2 ≤ 8*r by linarith [r_bounds.1]) hs h le_rfl
  have h₂ := expWeight hd hC he hr (zero_lt_one.trans hd.1) h le_rfl
  rw [show X (log D.H) = D.H from exp_log hd.2.1] at h₂
  have hm := massPos hd
  have hh := hd.2.1
  have hk := zero_lt_one.trans hd.1
  have hp := zero_lt_one.trans_le hs
  unfold weight chargeAt
  simp_rw [mul_add,sum_add_distrib]
  rw [avgSum]
  apply (add_le_add h₁ h₂).trans
  linarith only [show 0 ≤ 2*C*D.mass*(D.H/D.κ)^(r/4) by positivity,
    show 0 ≤ growth (r/4)*exp (r/4)*C*D.mass*s^(1-8*r) by positivity]

end Upper

end
end Manuscript
