-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.RampRun

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Ramp

lemma absParts {e : ℝ} (he : |e| = 1) : e*e = 1 := by
  rw [← sq,← sq_abs,he,one_pow]

lemma bounds {W H x m : ℝ} (hw : 1 ≤ W) (hh : 0 < H) (hb : H ≤ W) (hx : 0 ≤ x)
    (hm : H ≤ exp m*min H x) :
    H^2*exp (-2*m)/(9*W) ≤ min (q W H x) (g W H x*z W H x-q W H x) := by
  have hp : 0 < W := by linarith
  obtain ⟨ha,_,hg,_,_,hu,_⟩ := base hp hh hb hx
  have he : H*exp (-m) ≤ min H x := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm]
    exact hm
  have hb' : H*exp (-m) ≤ 3*W*a W H x := by
    rw [mul_comm (3*W),← div_le_iff₀ (by positivity)]
    apply le_min
    · exact div_le_div₀ hx (he.trans (min_le_right _ _)) (by positivity) (by linarith)
    exact div_le_div₀ hh.le (he.trans (min_le_left _ _)) (by positivity) (by linarith)
  have hs := pow_le_pow_left₀ (by positivity) hb' 2
  have hl : H^2*exp (-2*m)/(9*W) ≤ W*(a W H x)^2 := by
    rw [show -2*m = -m + -m by ring, exp_add,div_le_iff₀ (by positivity)]
    linarith only [hs]
  rw [dual hp hh hb hx]
  exact le_min (hl.trans (le_add_of_nonneg_right hu))
    (hl.trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hg) (by positivity))))

variable {W H x t : ℝ}

def potential (W H t : ℝ) :=
  (min |t| H)^2/(4*W) + (|t| - min |t| H)

lemma tailLinear (hw : 0 < W) (_hh : 0 < H) {b d : ℝ}
    (_hb : 0 ≤ b) (_hb' : 2*W*b ≤ H)
    (hd : d ≤ 1) (hdb : b ≤ d) (hbH : d = b ∨ 2*W*b = H) (ht : 0 ≤ t) :
    d*t ≤ d*(2*W*b) - W*b^2 + potential W H t := by
  let r := min t H
  have he : (d-b)*r ≤ (d-b)*(2*W*b) := by
    rcases hbH with e|e
    · simp [e]
    rw [e]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) (sub_nonneg.mpr hdb)
  have hu := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr (show r ≤ t from min_le_left _ _))
  have hv : b*r ≤ W*b^2 + r^2/(4*W) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (r-2*W*b)]
  rw [potential,abs_of_nonneg ht]
  change d*t ≤ d*(2*W*b) - W*b^2 + (r^2/(4*W) + (t-r))
  linarith only [hv,he,hu]

lemma priced (hw : 0 < W) (hh : 0 < H) (hb : H ≤ W) (hx : 0 ≤ x) :
    0 ≤ z W H x ∧ potential W H (z W H x) = q W H x := by
  obtain ⟨ha,hc,hg,_,hm,hu,hu'⟩ := base hw hh hb hx
  have hz : 2*W*a W H x ≤ z W H x := sub_nonneg.mp hu
  have hz' : 0 ≤ z W H x := le_trans (by positivity) hz
  have he : min (z W H x) H = 2*W*a W H x := by
    apply le_antisymm _ (le_min hz hc)
    rcases hu' with he|he
    · exact (min_le_left _ _).trans (sub_nonpos.mp he.le)
    rcases hm with hm|hm
    · rw [← hm,he] at hc;linarith
    exact (min_le_right _ _).trans hm.ge
  refine ⟨hz',?_⟩
  rw [potential,abs_of_nonneg hz',he,q,u]
  field_simp;ring

lemma rampSupport (hw : 0 < W) (hh : 0 < H) (hb : H ≤ W) (hx : 0 ≤ x)
    {e : ℝ} (he : |e|=1) (t : ℝ) :
    e*g W H x*(t-e*z W H x) ≤ potential W H t - potential W H (e*z W H x) := by
  obtain ⟨ha,hc,hg,hg',hm,_⟩ := base hw hh hb hx
  have hp : potential W H (e*z W H x) = q W H x := by
    rw [← (priced hw hh hb hx).2];simp [potential,abs_mul,he]
  have hs := tailLinear hw hh ha hc hg' hg hm (abs_nonneg t)
  have hu : e*g W H x*t ≤ g W H x*|t| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,he,one_mul,abs_of_nonneg (ha.trans hg)]
  rw [show potential W H |t| = potential W H t by simp [potential]] at hs
  rw [hp,mul_sub,mul_mul_mul_comm e _ e _,absParts he,one_mul]
  linarith only [hu,hs,dual hw hh hb hx]

lemma pair {W H x t e f : ℝ} (hw : 0 < W) (hh : 0 < H) (hb : H ≤ W) (hx : 0 ≤ x)
    (ht : 0 ≤ t) (he : |e| = 1) (hf : |f| = 1) :
    (e*g W H x)*(f*z W H t) ≤ e*g W H x*(e*z W H x)-q W H x+q W H t := by
  have hu := rampSupport hw hh hb hx he (f*z W H t)
  have pe : potential W H (e*z W H x) = q W H x := by
    rw [← (priced hw hh hb hx).2]; simp [potential, abs_mul, he]
  have pf : potential W H (f*z W H t) = q W H t := by
    rw [← (priced hw hh hb ht).2]; simp [potential, abs_mul, hf]
  rw [pe,pf,mul_sub] at hu
  linarith only [hu]

end Ramp

end
end Manuscript
