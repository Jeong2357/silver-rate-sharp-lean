-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.WindowPower

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

def growth (q : ℝ) := (1-exp (-q))⁻¹
lemma growthPos {q : ℝ} (hq : 0 < q) : 0 < growth q :=
  inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hq)))

lemma expWeight {q C d : ℝ} (hd : D.std B M) (hc : 0 < C)
    (h : ∀ y ≤ log D.H, weight D y (y+1) (fun _ => 1) ≤ C*D.mass)
    (hq : 0 < q) (hd' : 0 < d) (hb : s ≤ b) (hh : b ≤ log D.H) :
    weight D s b (fun v => (D.b v/d)^q) ≤ (growth q*exp q*C)*D.mass*(X b/d)^q := by
  let G := fun y : ℝ => growth q*(X y/d)^q
  let f := fun v => (|D.b v|/d)^q
  have hp := growthPos hq
  have hx (y : ℝ) : 0 < X y := exp_pos _
  have h₁ (y : ℝ) : (X (y+1)/d)^q = exp q*(X y/d)^q := by
    rw [X,X,add_comm y,exp_add,mul_div_assoc,mul_rpow (exp_pos _).le (by positivity),
      rpow_def_of_pos (exp_pos 1),log_exp,one_mul]
  have h₂ (y : ℝ) : G (y+1)-G y = (X (y+1)/d)^q := by
    unfold G growth
    have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hq))
    rw [h₁,← mul_sub,inv_mul_eq_div,div_eq_iff he.ne',exp_neg]
    field_simp
    <;> ring
  have h₃ (y : ℝ) (_ : y ∈ Set.Icc s b) :
      0 ≤ G (y+1)-G y ∧ ∀ v ∈ Icc 1 D.n, 0 < D.b v →
      log (D.b v) ∈ Set.Ioc y (y+1) → f v ≤ G (y+1)-G y := by
    rw [h₂]
    refine ⟨(rpow_pos_of_pos (div_pos (hx _) hd') q).le,?_⟩
    intro v _ hv hv'
    unfold f
    rw [abs_of_pos hv]
    exact rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      ((log_le_iff_le_exp hv).mp hv'.2) hd'.le) hq.le
  obtain ⟨z,hz,hu⟩ := unitSum hd hc h hb hh (f:=f)
    (fun _ => rpow_nonneg (div_nonneg (abs_nonneg _) hd'.le) _) G h₃
  have h₄ : G z-G s ≤ growth q*(exp q*(X b/d)^q) := by
    rw [← h₁]
    apply (sub_le_self _ (mul_pos hp (rpow_pos_of_pos (div_pos (hx _) hd') _)).le).trans
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow (div_pos (hx z) hd').le
      (div_le_div_of_nonneg_right (exp_le_exp.mpr hz.2) hd'.le) hq.le) hp.le
  apply le_trans _ (hu.trans ((mul_le_mul_of_nonneg_right h₄ (mul_pos hc (massPos hd)).le).trans_eq (by ring)))
  apply weightMono hd
  intro v _ hv _
  unfold f
  rw [abs_of_pos hv]

end Upper

end
end Manuscript
