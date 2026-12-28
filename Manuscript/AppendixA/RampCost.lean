-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.RampBack

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Ramp
variable {W H x t κ h : ℝ}

def cost (W κ h : ℝ) := log (1+|h|/W)+loss h (1/κ)

lemma costExp (hw : 0 < W) (κ h : ℝ) :
    1+|h|/W ≤ exp (cost W κ h) := by
  unfold cost
  exact (exp_log (by positivity : 0 < 1+|h|/W)).symm.trans_le
    (exp_le_exp.mpr (le_add_of_nonneg_right (le_max_left _ _)))

lemma clip (hk : 1 < κ) : |1-1/κ| ≤ 1 := by
  have ht : 0 < κ := by linarith
  rw [abs_le]; constructor <;> linarith [(one_div_le_one_div_of_le zero_lt_one hk.le),one_div_pos.mpr ht]

lemma upper (hw : 0 < W) (hh : 0 < H) (hb : H ≤ W) (hk : 1 < κ)
    (hn : 1-h/κ ≠ 0) (hx : 0 ≤ x) (ht : 0 ≤ t) (he : step W H κ h x = t) :
    x+W ≤ exp (cost W κ h)*(t+W) := by
  have hk' : 0 < κ := by linarith
  obtain ⟨ha,_,hg,hg',_⟩ := base hw hh hb hx
  rw [stepEq hk'] at he
  have he' : |1-h/κ| * x ≤ t+|h| := by
    have h₁ := le_abs_self (dir κ h*h*(1-1/κ)*g W H x)
    rw [abs_mul,abs_mul,abs_mul,dabs,one_mul,abs_of_nonneg (ha.trans hg)] at h₁
    have h₂ := mul_le_mul (clip hk) hg' (ha.trans hg) zero_le_one
    linarith [mul_le_mul_of_nonneg_left h₂ (abs_nonneg h)]
  have h₃ : |1-h/κ|⁻¹ ≤ exp (loss h (1/κ)) := by
    apply le_trans _ (exp_le_exp.mpr (le_max_right _ _))
    rw [exp_neg,show 1/κ*h = h/κ by ring,exp_log (abs_pos.mpr hn)]
  have ht' := mul_le_mul h₃ he' (by positivity) (exp_pos _).le
  rw [inv_mul_cancel_left₀ (abs_pos.mpr hn).ne'] at ht'
  have h₄ := one_le_exp_iff.mpr (show 0 ≤ loss h (1/κ) from le_max_left _ _)
  unfold cost
  rw [exp_add,exp_log (by positivity)]
  have h₅ : t+|h|+W ≤ (1+|h|/W)*(t+W) := by
    field_simp
    nlinarith [mul_nonneg (abs_nonneg h) ht]
  linarith only [ht',mul_le_mul_of_nonneg_right h₄ hw.le,
    mul_le_mul_of_nonneg_left h₅ (exp_pos (loss h (1/κ))).le]

lemma lower (hw : 0 < W) (hh : 0 < H) (hb : H ≤ W) (hk : 1 < κ) (hwk : 2*W ≤ κ)
    (hx : 0 ≤ x) (he : step W H κ h x = t) :
    min H t ≤ exp (cost W κ h)*min H x := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (costExp hw κ h) (le_min hh.le hx))
  rcases le_total H x with hm|hm
  · rw [min_eq_left hm]
    exact (min_le_left _ _).trans (le_mul_of_one_le_left hh.le (le_add_of_nonneg_right (by positivity)))
  rw [min_eq_right hm]
  apply (min_le_right _ _).trans
  have hk' : 0 < κ := by linarith
  have hc : g W H x ≤ x/(2*W) := by
    rw [(small hw hh hm hb).2]
    exact div_le_div_of_nonneg_left hx (by positivity) (by linarith)
  have hp := base hw hh hb hx
  have hg := hp.1.trans hp.2.2.1
  rw [stepEq hk'] at he
  have he' := neg_le_abs (dir κ h*h*(1-1/κ)*g W H x)
  rw [abs_mul,abs_mul,abs_mul,dabs,one_mul,abs_of_nonneg hg] at he'
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul (clip hk) hc hg zero_le_one) (abs_nonneg h)
  have h₂ := abs_sub 1 (h/κ)
  rw [abs_one,abs_div,abs_of_pos hk'] at h₂
  have h₃ := h₂.trans (add_le_add_right (div_le_div_of_nonneg_left (abs_nonneg h)
    (by positivity : 0 < 2*W) hwk) _)
  have h₄ : |h| *(1*(x/(2*W)))+(1+|h|/(2*W))*x = (1+|h|/W)*x := by ring
  linarith only [h₄,h₁,he',he,mul_le_mul_of_nonneg_right h₃ hx]
end Ramp

end
end Manuscript
