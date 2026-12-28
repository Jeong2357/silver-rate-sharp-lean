-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Maximum
import Manuscript.Section7.Missed

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

def slow (y : ℝ) := y^((-1:ℝ)/200)
lemma clipped (hd : D.std B M) (hy : 1 ≤ y) :
    truncated D (clip D y) = (∫ u in (0:ℝ)..low y, N D.h D.w u)/(δ y*X y) := by
  rw [← layerCake D.n D.h D.w hd.2.2.2.2.2.1.1 _ (sizes hy).2.2.1]
  let f := fun x : ℝ => min (max x 0) (low y)
  have he : prefixSum D.h D.w f = truncated D (fun v => f (D.b v)) := by
    unfold prefixSum truncated Data.avg expectation
    apply sum_congr rfl
    intro i _
    dsimp only
    rw [← sumPrefixEq D f _ (Nat.le_of_lt_succ i.isLt),show Ioc 0 i.val = Icc 1 i.val by ext; simp only [mem_Icc,mem_Ioc]; omega]
  rw [he,div_eq_inv_mul, truncated,truncated,← avgMul]
  apply congrArg D.avg
  ext i
  simp only [clip,f,div_eq_inv_mul,mul_sum]

lemma smallCount (hd : D.std B M) (hy : 1 ≤ y) (hh : y < log D.H) :
    truncated D (clip D y) ≤ 5*D.mass*(X y)^(-r)*δ y := by
  obtain ⟨hx,hp,hl,_⟩ := sizes hy
  have hw := massPos hd
  have hu := zero_lt_one.trans_le hy
  have hm : 0 < margin y := rpow_pos_of_pos hu _
  have ht : low y ≤ D.H := (mul_le_of_le_one_right hx.le
    (rpow_le_one_of_one_le_of_nonpos hy (by norm_num : (-1:ℝ)/5 ≤ 0))).trans
      ((lt_log_iff_exp_lt hd.2.1).mp hh).le
  have hn := integratedWeight (B:=D.mass) (h:=D.h) (w:=D.w) hl
    (fun u h₁ h₂ => hd.2.2.2.2.2.2.2.1 u h₁ (h₂.trans ht))
  have hδ : margin y^(1-r) ≤ δ y*δ y := by
    rw [margin,δ,← rpow_mul hu.le,← rpow_add hu]
    exact rpow_le_rpow_of_exponent_le hy (by linarith [r_bounds.2])
  rw [clipped hd hy,div_le_iff₀ (by positivity)]
  apply hn.trans
  rw [low,mul_rpow hx.le hm.le,show 1-r = -r+1 by ring,rpow_add_one hx.ne',
    show -r+1 = 1-r by ring,← mul_div_assoc,div_le_iff₀ (by linarith [r_bounds.2])]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ
    (mul_pos (rpow_pos_of_pos hx _) hx).le) hw.le)
  linarith only [mul_le_mul_of_nonneg_left (show 1 ≤ 5*(1-r) by linarith [r_bounds.2])
    (by positivity : 0 ≤ D.mass*(X y)^(-r)*X y*(δ y*δ y))]

end Few

end
end Manuscript
