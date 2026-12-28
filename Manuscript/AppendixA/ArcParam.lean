-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Exceptional
import Manuscript.AppendixA.ArcBeta

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

variable {D : Data} {y B M : ℝ} {k i j u : ℕ}

def params (D : Data) (y : ℝ) := wide (Y D y) D.κ ∧ 1 ≤ y ∧ y ≤ log (Y D y) ∧
  2 ≤ Λ D y ∧ 4*Y D y ≤ D.κ ∧ Y D y / D.κ ≤ 1/Λ D y ∧ (Y D y)^2/D.κ ≤ P D y/Λ D y

lemma parameters : uniform params := by
  intro B hB
  obtain ⟨s,_,m,_,h⟩ := scaleBounds B hB
  refine ⟨max 1000000000 s,by simp,max 16 m,by simp,?_⟩
  intro D hd y hy hh
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hy
  obtain ⟨hw,hg,hl⟩ := wideData hd (le_max_left ..) h₁ hh
  have hk := (zero_lt_one.trans hw.1).trans_le hw.2.2
  have hp : 0 < Λ D y := by linarith
  obtain ⟨hv,hq⟩ := h D (weakenStd hd (le_max_right ..)) y h₂ hh
  rw [zpow_neg] at hv
  norm_num at hv
  have h₃ : 8 ≤ Λ D y^3 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hl 3]
  have ht : Λ D y ≤ Λ D y^3 := by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ Λ D y) (by decide : 1 ≤ (3:ℕ))
  refine ⟨hw,by linarith,hg,hl,?_,?_,hq⟩
  · have hm : Y D y/D.κ ≤ 1/4 :=
      hv.trans (by rw [← one_div];exact one_div_le_one_div_of_le (by norm_num) (by linarith))
    linarith [(div_le_iff₀ hk).mp hm]
  exact hv.trans (by rw [← one_div]; exact one_div_le_one_div_of_le hp ht)

lemma cheapBeta (h : params D y) (hs : ¬long D y (Ioo k j))
    (hi : i ∈ Ico k j) (hu : u ∈ Ico i j) :
    0 < factor D i u ∧ factor D i u ≤ 1+4/Λ D y ∧ factor D i u ≤ 3 ∧
    (factor D i u-1)*(D.κ-1) ≤ factor D i u*(peak D i j+P D y/Λ D y) := by
  obtain ⟨hw,_,_,hl,hy,hq,hh⟩ := h
  have hp := zero_lt_one.trans hw.1
  have hk := hp.trans_le hw.2.2
  have ha : 0 < Λ D y := by linarith
  obtain ⟨hb,hr⟩ := betaLog hk (by linarith) hs hi hu
  let b := factor D i u
  have he : (Y D y)^2/D.κ ≤ Y D y := (div_le_iff₀ hk).mpr
    (by nlinarith [hw.2.2])
  have hm : D.κ*log b ≤ 2*Y D y := by unfold b;linarith [shortPeak hs hi]
  have hu' : b-1 ≤ b*log b := by
    have h₁ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hb)) hb.le
    rw [log_inv,mul_sub,mul_inv_cancel₀ hb.ne'] at h₁
    unfold b;linarith
  have hv : log b ≤ 1/2 := by rw [← mul_le_mul_iff_right₀ hk];linarith
  have hb' : b ≤ 2 := by nlinarith [show 0 < b from hb]
  have h₁ : log b ≤ 2/Λ D y := by
    rw [← mul_le_mul_iff_right₀ hk]
    have hh' := (div_le_iff₀ hk).mp hq
    simp only [div_eq_mul_inv] at hh' ⊢
    linarith
  refine ⟨hb,?_,by change b ≤ 3;linarith,?_⟩
  · change b ≤ _
    linarith [mul_le_mul h₁ hb' (show 0 ≤ b from hb.le) (by positivity),show
      2/Λ D y*2=4/Λ D y by ring]
  rcases le_or_gt b 1 with h|h
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith [hw.1,hw.2.2])).trans
      (mul_nonneg hb.le (add_nonneg (peakRange D (mem_Ico.mp hi).2).1 (by unfold P X;positivity)))
  unfold b at h hu'
  linarith only [h,mul_le_mul_of_nonneg_left (hr.trans (add_le_add le_rfl hh)) hb.le,
    mul_le_mul_of_nonneg_right hu' hk.le]

end Arc

end
end Manuscript
