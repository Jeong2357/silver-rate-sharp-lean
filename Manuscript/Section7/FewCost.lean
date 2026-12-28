-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FewSmall
import Manuscript.Section7.FewLong

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma capCount (hd : D.std B M) (ht : star t D.H) (hy : 1 ≤ y) (hy' : y ≤ t) :
    N D.h D.w (cap y) ≤ D.mass*(X y)^(-r)*slow y := by
  obtain ⟨hx,_,_,hc⟩ := sizes hy
  have hp := zero_lt_one.trans_le hy
  have hcap : cap y = y^((1:ℝ)/100)*X y := by
    rw [cap,δ,← rpow_mul hp.le]
    norm_num
  have hh : cap y ≤ D.H := by
    rw [hcap,mul_comm,← ht.2]
    apply mul_le_mul (exp_le_exp.mpr hy') _ (by positivity) (exp_pos _).le
    rw [← rpow_natCast]
    exact (rpow_le_rpow_of_exponent_le hy (by norm_num : (1:ℝ)/100 ≤ (↑(32:ℕ):ℝ))).trans
      (rpow_le_rpow hp.le hy' (by positivity))
  apply (hd.2.2.2.2.2.2.2.1 _ hc hh).trans
  rw [hcap,mul_rpow (by positivity) hx.le,← rpow_mul hp.le,mul_comm _ (X y ^ (-r)),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le hy (by linarith [r_bounds.1])) (rpow_pos_of_pos hx _).le)
      (massPos hd).le

def base (D : Data) (y : ℝ) := (X y)^r/y
def risk (D : Data) (y : ℝ) := (X y)^r*missed D y/y
lemma priceBound (hB : 0 < B) : ∃ K > 0, centralAt B fun D y =>
    risk D y ≤ K*D.mass*errorTerm D y + 7*D.mass*y^((-201:ℝ)/200) +
      2*(base D y*truncated D (rareStep D y)) + 2*(base D y*truncated D (closeStep D y)) := by
  obtain ⟨K,hk,s,_,m,hm,h⟩ := longCount hB
  refine ⟨_,hk,max (1000^50) s,by norm_num,_,hm,?_⟩
  intro D hd t ht y hy
  obtain ⟨hu,hs⟩ := max_le_iff.mp hy.1
  have h₁ := (Geometry.small hu).1
  have h₂ : 2 ≤ y := le_trans (by norm_num) hu
  have hh := Level.below hd ht h₂ hy.2
  have hx : 0 < X y := exp_pos _
  have hw := massPos hd
  have hp := zero_lt_one.trans_le h₁
  have he := (rpow_pos_of_pos hp _).trans_le (errorLower hd h₂ hh).1
  have hv := missedPrice hd hu
  rw [splitFee] at hv
  have hδ : δ y ≤ slow y := rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  have hsmall := (smallCount hd h₁ hh).trans
    (mul_le_mul_of_nonneg_left hδ (by positivity))
  have hb : missed D y ≤ D.mass*(X y)^(-r)*(K*errorTerm D y+7*slow y)
      + 2*truncated D (rareStep D y)+2*truncated D (closeStep D y) := by
    linarith only [hv,h D hd t ht y ⟨hs,hy.2⟩,capCount hd ht h₁ hy.2,hsmall]
  rw [risk,mul_div_right_comm]
  apply le_trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have hw' : (X y)^r/y*(D.mass*(X y)^(-r)) = D.mass/y := by
    rw [rpow_neg hx.le]
    have := rpow_pos_of_pos hx r
    field_simp
  rw [mul_add,mul_add,← mul_assoc,hw',show (-201:ℝ)/200= -1/200-1 by norm_num,
    rpow_sub_one hp.ne',base]
  unfold slow
  have hq := mul_le_mul_of_nonneg_right (div_le_self hw.le h₁) (mul_pos hk he).le
  simp only [div_eq_mul_inv] at hq ⊢
  linarith

end Few

end
end Manuscript
