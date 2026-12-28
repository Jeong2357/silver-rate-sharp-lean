-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Exceptional
import Manuscript.AppendixA.PeakSum

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

variable {D : Data} {k j : ℕ} {y : ℝ}

lemma gainLog {X P S R m : ℝ} (hp : 0 < P) (hs : 0 ≤ R)
    (hx : 0 < X) (hp' : P ≤ X) (h : S ≤ 6*X) (hm : 0 ≤ m)
    (hr : R ≤ S-X*m) :
    log (P/6+R) ≤ log (S+P/6)-m/7 := by
  have hu : 0 ≤ S := by nlinarith
  have hv : 0 < S+P/6 := by positivity
  have he := log_le_sub_one_of_pos (show 0 < (P/6+R)/(S+P/6) by positivity)
  rw [log_div (by positivity) hv.ne'] at he
  have hc : (P/6+R)/(S+P/6) ≤ 1-m/7 := by
    rw [div_le_iff₀ hv]
    nlinarith [mul_le_mul_of_nonneg_right (show S+P/6 ≤ 7*X by linarith) hm]
  linarith

lemma logDecrease (hy : 0 < y) (hl : 1 ≤ Λ D y)
    (hkj : k < j) (hs : sumPos D k j ≤ 6*X y) (he : negEvent D y k j) :
    log (P D y/6+peak D k j) ≤ log (sumPos D k j+P D y/6)-y^((-1:ℝ)/5)/7 := by
  have hx : 0 < X y := exp_pos _
  have hp := zero_lt_one.trans_le hl
  exact gainLog (div_pos hx hp) (peakRange D hkj).1 hx (div_le_self hx.le hl)
    hs (by positivity) (peakGain he)

lemma firstLog {R P x C y L w : ℝ} (hr : 0 ≤ R) (hp : 0 < P) (hx : 0 < x) (hc : 0 < C)
    (hy : 0 < y) (hl : 0 < L) (hw : w+P/L ≤ P/6)
    (h : x ≤ (1+C/y+C/L)*(w+P/L+R)+C*P/L) :
    log x ≤ log (P/6+R)+(7*C)/y+(7*C)/L := by
  have hm := mul_le_mul_of_nonneg_left (add_le_add_left hw R)
    (show 0 ≤ 1+C/y+C/L by positivity)
  have hu : x/(P/6+R) ≤ 1+7*C/y+7*C/L := by
    rw [div_le_iff₀ (by positivity)]
    rw [mul_div_assoc] at h
    rw [show 7*C/y = 7*(C/y) by ring,show 7*C/L = 7*(C/L) by ring]
    linarith only [h,hm,show 0 ≤ C/y*P by positivity,show 0 ≤ C/y*R by positivity,
      show 0 ≤ C/L*R by positivity,show C*(P/L)=C/L*P by ring]
  have he := log_le_sub_one_of_pos (show 0 < x/(P/6+R) by positivity)
  rw [log_div hx.ne' (by positivity)] at he
  linarith

end Arc

end
end Manuscript
