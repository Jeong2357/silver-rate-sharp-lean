-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.TagProof
import Manuscript.AppendixB.Comparison

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {B M y : ℝ}
lemma weakenStd {m : ℝ} (hd : D.std B M) (hm : m ≤ M) : D.std B m := by
  obtain ⟨ha,hb,hc,he,⟨hu,hv,hw⟩,h⟩ := hd
  exact ⟨ha,hb,hc,he,⟨hm.trans hu,hm.trans hv,hm.trans hw⟩,h⟩

lemma midErr (hd : D.std B M) (hy : 2 ≤ y) (hh : y < log D.H)
    (hl : 2 ≤ Λ D y) {K : ℝ} (hk : 0 < K)
    (he : (Λ D y)^(-r/4) ≤ K*errorTerm D y) :
    lowerMid D y ^ (-r) / log (Λ D y) ≤
      (X y)^(-r)*((16+2*K)*errorTerm D y) := by
  have ha : 0 < Λ D y := by linarith
  have hx : 0 < X y := exp_pos _
  have hp := (rpow_pos_of_pos (by linarith : 0 < y) _).trans_le (errorLower hd hy hh).1
  have h₁ : 1/2 ≤ log (Λ D y) := by
    have ht := log_le_log (by norm_num : (0:ℝ)<2) hl
    linarith [productLog 2 (by norm_num)]
  have hx' := rpow_pos_of_pos hx (-r)
  unfold lowerMid
  rcases le_total D.H (X y * Λ D y ^ ((1:ℝ)/4)) with h|h
  · rw [min_eq_left h,show D.H^(-r)=X y^(-r)*(X y/D.H)^r by
      rw [div_rpow hx.le hd.2.1.le,rpow_neg hd.2.1.le,rpow_neg hx.le]
      have := rpow_pos_of_pos hx r
      field_simp]
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hx'.le
    linarith [ratioError hd hy hh hl,mul_pos hk hp]
  rw [min_eq_right h, mul_rpow hx.le (rpow_nonneg ha.le _),← rpow_mul ha.le,
    show (1:ℝ)/4*(-r)= -r/4 by ring,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hx'.le
  apply (div_le_div_of_nonneg_left (rpow_nonneg ha.le _) (by norm_num : (0:ℝ)<1/2) h₁).trans
  linarith

lemma paidError (hd : D.std B M) (hy : 2 ≤ y) (hh : y < log D.H) (hb : 0 < B) :
    prefixSum D.h D.w (fun b => loss b (1/D.κ)) ≤ B * D.mass * (X y)^(-r)*errorTerm D y := by
  obtain ⟨_,hk,_,hq,hq'⟩ := errorParams hd hy hh
  have h₁ := rpow_le_rpow_of_exponent_ge hq hq'.le (by linarith [r_bounds.1] : (1:ℝ)/30 ≤ r)
  apply hd.2.2.2.2.2.2.2.2.trans
  rw [← massRatio D (y:=y) hd.2.1,← mul_assoc,← mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right h₁ hk.le).trans (errorLower hd hy hh).2.1)
    (mul_nonneg (mul_nonneg hb.le (massPos hd).le) (rpow_nonneg (exp_pos _).le _))

theorem exceptional : ExceptionalCost := by
  obtain ⟨C,hC,hbudget⟩ := topBudget
  obtain ⟨K,hK,hsmall⟩ := lambdaError
  intro B hb
  obtain ⟨y₀,_,M,_,hs⟩ := hsmall B hb
  refine ⟨3*4*C*(16+2*K)+B,by positivity,max 2 y₀,by simp,max 16 M,by simp,?_⟩
  intro D hd y hy hh F hF hdisj
  obtain ⟨hy,hy'⟩ := max_le_iff.mp hy
  obtain ⟨hl,_,hk⟩ := sizeLambda hd.2.2.1 hd.2.1
    ((le_max_left _ _).trans hd.2.2.2.2.1.2.1) hy hh
  have hH : 1 ≤ D.H := by linarith [(le_max_left 16 M).trans hd.2.2.2.2.1.1]
  have he := midErr hd hy hh hl hK (hs D (weakenStd hd (le_max_right _ _)) y hy' hh)
  have hlog : 0 < log (Λ D y) := log_pos (by linarith)
  obtain ⟨ha,ha',hlog'⟩ := midLog hy hl hH
  have hpr := (logExtract hd ha ha' ((midBounds hl).2.trans hk.le)).trans
    (hbudget _ _ D hd _ ha (min_le_left _ _))
  have hm := mul_pos hC (massPos hd)
  have h₁ : prefixSum D.h D.w (price (mid D y)) ≤
      4*(C*D.mass*(lowerMid D y ^ (-r)/log (Λ D y))) := by
    rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hlog]
    have h₃ : 0 ≤ prefixSum D.h D.w (price (mid D y)) := by
      unfold prefixSum expectation
      apply sum_nonneg
      intro i _
      apply mul_nonneg (hd.2.2.2.2.2.1.1.1 i)
      apply List.sum_nonneg
      intro x hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
      exact priceNonneg (midBounds hl).1 _
    linarith [mul_le_mul_of_nonneg_left hlog' h₃]
  apply (familyEstimate F hl hd.2.2.2.2.2.1.1 hF hdisj).trans
  have hprice := h₁.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he hm.le) (by norm_num : (0:ℝ) ≤ 4))
  linarith only [hprice,paidError hd hy hh hb]

end
end Manuscript
