-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.ArcParam

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

variable {D : Data} {y B M : ℝ} {k i j u : ℕ}

variable {z g' : ℕ → Plane}

lemma firstFree (h : wide (Y D y) D.κ) (hr : planeRun D y k j z g') (hi : i ∈ Ico k j) :
    ∃ u ∈ Ico i j, g' u ≠ tip (Y D y) ∧ ∀ v ∈ Ico i u, g' v = tip (Y D y) := by
  have hx : z (j-1) = start (Y D y) := hr.1
  obtain ⟨hki,hij⟩ := mem_Ico.mp hi
  have he := (hr.2.1 (j-1) (mem_Ico.mpr (by omega))).2
  have hg : g' (j-1) = start (Y D y) := by
    rw [← footEq h.1 he,hx]
    apply insideFoot h.1 (startPos h.1)
    change (max (1/Y D y-alpha (Y D y)) 0)^2+(1+alpha (Y D y))^2 ≤ _
    rw [max_eq_right (sub_nonpos.mpr (switchBounds h).2.2.2.2)]
    simp
  let S := (Ico i j).filter fun v => g' v ≠ tip (Y D y)
  have hn : S.Nonempty := by
    refine ⟨j-1,mem_filter.mpr ⟨mem_Ico.mpr (by omega),?_⟩⟩
    rw [hg];intro he'
    exact one_ne_zero (show (1:ℝ) = 0 from congrArg (fun w : Plane => w 1) he')
  obtain ⟨hm,ht⟩ := mem_filter.mp (min'_mem S hn)
  refine ⟨_,hm,ht,?_⟩
  intro v hv
  by_contra! hh
  exact (mem_Ico.mp hv).2.not_ge (min'_le S v (mem_filter.mpr
    ⟨mem_Ico.mpr ⟨(mem_Ico.mp hv).1,(mem_Ico.mp hv).2.trans (mem_Ico.mp hm).2⟩,hh⟩))

lemma coeffBound (h : params D y) {b : ℝ} (hb : b ≤ 1+4/Λ D y) (hb' : b ≤ 3) :
    b*(1+2*alpha (Y D y)) ≤ 1+64/y+64/Λ D y := by
  obtain ⟨hw,hy,hl,hΛ,_⟩ := h
  have hp := zero_lt_one.trans_le hy
  have ha := alphaPos hw.1
  have hh : alpha (Y D y) ≤ 8/y := by
    rw [alpha,div_le_div_iff₀ (log_pos hw.1) hp]
    nlinarith [pi_lt_four]
  have he : 4/Λ D y ≤ 64/Λ D y := div_le_div_of_nonneg_right (by norm_num) (by linarith)
  simp only [div_eq_mul_inv] at hh he hb ⊢
  linarith [mul_le_mul_of_nonneg_right hb' ha.le]

lemma sizeFromTip (h : params D y) (hs : ¬long D y (Ioo k j))
    (hr : planeRun D y k j z g') (hi : i ∈ Ico k j) :
    ‖z i‖ ≤ (1+64/y+64/Λ D y)*(√(Y D y)+P D y/Λ D y+peak D i j) ∧
      z i 1 ≤ 3*√(Y D y) := by
  obtain ⟨u,hu,hn,ht⟩ := firstFree h.1 hr hi
  have hv := Ico_subset_Ico_left (mem_Ico.mp hi).1 hu
  have hx := runBound h.1 hr u hv hn
  obtain ⟨hp,hb,hb',hc⟩ := cheapBeta h hs hi hu
  have hw := zero_lt_one.trans h.1.1
  have hk := hw.trans_le h.1.2.2
  have he : z i = factor D i u • z u + ((factor D i u-1)*(D.κ-1)) • tip (Y D y) := by
    apply product D y k j z g' hr i u (mem_Ico.mp hi).1 (mem_Ico.mp hu).1 (mem_Ico.mp hu).2 ht _ hk
    intro v hv'
    have hm := shortBound hs (mem_Ioo.mpr ⟨(mem_Ico.mp hi).1.trans_lt (mem_Ioc.mp hv').1,
      (mem_Ioc.mp hv').2.trans_lt (mem_Ico.mp hu).2⟩)
    exact ne_of_lt (by linarith [le_abs_self (D.b v),h.2.2.2.2.1])
  have hz := (hr.2.1 u hv).1
  have hl : 0 < Λ D y := by linarith [h.2.2.2.1]
  have hy := zero_lt_one.trans_le h.2.1
  have hf : 0 ≤ P D y/Λ D y + peak D i j :=
    add_nonneg (by unfold P X;positivity) (peakRange D (mem_Ico.mp hi).2).1
  constructor
  · rw [he,add_assoc (√(Y D y))]
    rcases le_or_gt (factor D i u) 1 with hh|hh
    · apply (betaBelow (h.1.1.le.trans h.1.2.2) hp.le hh (fun l => (hz l).le)
        (nonneg (tipMem h.1.1)) (by rw [← he]; exact fun l => ((hr.2.1 i hi).1 l).le)).trans
      exact (hx.trans (le_add_of_nonneg_right hf)).trans
        (le_mul_of_one_le_left (add_nonneg (sqrt_nonneg (Y D y)) hf) (show 1 ≤ 1+64/y+64/Λ D y by linarith [div_pos (by norm_num : (0:ℝ)<64) hy,div_pos (by norm_num : (0:ℝ)<64) hl]))
    apply (norm_add_le ..).trans
    have hm := normK h.1.1 (tipMem h.1.1)
    have ha := alphaPos h.1.1
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hh.le) (by linarith [h.1.1,h.1.2.2]))]
    apply le_trans _ (mul_le_mul_of_nonneg_right (coeffBound h hb hb') (add_nonneg (sqrt_nonneg _) hf))
    have hv' := mul_le_mul hc hm (norm_nonneg _)
      (mul_nonneg hp.le (by rwa [add_comm]))
    linarith only [hv',mul_le_mul_of_nonneg_left hx hp.le,
      mul_nonneg (mul_pos hp ha).le (sqrt_nonneg (Y D y))]
  rw [he]
  change factor D i u*z u 1+((factor D i u-1)*(D.κ-1))*(0:ℝ) ≤ _
  rw [mul_zero,add_zero]
  have hs' : z u 1 ≤ ‖z u‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [normSq];linarith [sq_nonneg (z u 0)]
  exact mul_le_mul hb' (hs'.trans hx) (hz 1).le (by norm_num)

end Arc

end
end Manuscript
