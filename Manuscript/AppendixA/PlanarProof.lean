-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.ArcSize

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

variable {D : Data} {y B M : ℝ} {k i j u : ℕ}

lemma arcData (h : params D y) (hkj : k < j) (hs : ¬long D y (Ioo k j)) :
    ∃ x g, planeRun D y k j x g ∧
    (∀ i ∈ Ico k j, (∀ a, 0 ≤ x i a-g i a) ∧ ‖x i-g i‖ ≤ ⟪g i,x i-g i⟫_ℝ ∧
      ‖x i‖ ≤ 400*Y D y ∧ x i 1 ≤ 400*√(Y D y)) ∧
    ‖x k‖ ≤ (1+400/y+400/Λ D y)*(√(Y D y)+P D y/Λ D y+peak D k j) := by
  have hw := h.1.1
  have hk := (zero_lt_one.trans hw).trans_le h.1.2.2
  have hy := h.2.1
  have hl : 1 ≤ Λ D y := by linarith [h.2.2.2.1]
  have hp : 0 < P D y := div_pos (exp_pos _) (zero_lt_one.trans_le hl)
  obtain ⟨x,g,hr⟩ := construct hw hk hkj (fun i hi => by
    linarith [shortBound hs hi,le_abs_self (D.b i),h.2.2.2.2.1])
  have he (i : ℕ) (hi : i ∈ Ico k j) : 0 ≤ √(Y D y)+P D y/Λ D y+peak D i j :=
    add_nonneg (add_nonneg (sqrt_nonneg _) (div_nonneg hp.le (by linarith)))
      (peakRange D (mem_Ico.mp hi).2).1
  refine ⟨x,g,hr,?_,?_⟩
  · intro i hi
    obtain ⟨hz,hn⟩ := supportNorm hw (hr.2.1 _ hi).1 (hr.2.1 _ hi).2
    obtain ⟨ht,ht'⟩ := sizeFromTip h hs hr hi
    refine ⟨hz,hn,ht.trans ?_,by linarith [sqrt_nonneg (Y D y)]⟩
    have h₁ : P D y/Λ D y ≤ Y D y :=
      (div_le_self hp.le hl).trans ((div_le_self (show 0 ≤ X y from (exp_pos y).le) hl).trans
        (le_mul_of_one_le_right (exp_pos y).le hl))
    have h₂ : √(Y D y) ≤ Y D y := by nlinarith [sq_sqrt (zero_lt_one.trans hw).le]
    have ha : 1+64/y+64/Λ D y ≤ 129 := by
      linarith [div_le_self (by norm_num : (0:ℝ) ≤ 64) hy,div_le_self (by norm_num : (0:ℝ) ≤ 64) hl]
    linarith [shortPeak hs hi,mul_le_mul_of_nonneg_right ha (he i hi)]
  have hm : k ∈ Ico k j := mem_Ico.mpr ⟨le_rfl,hkj⟩
  apply (sizeFromTip h hs hr hm).1.trans
  apply mul_le_mul_of_nonneg_right _ (he k hm)
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by linarith)))
    (div_le_div_of_nonneg_right (by norm_num) (by linarith))

theorem arcTrajectory : PlaneTrajectory := by
  refine ⟨400,by norm_num,?_⟩
  intro B hB
  obtain ⟨s,h₁,m,h₂,h⟩ := parameters B hB
  refine ⟨_,h₁,_,h₂,?_⟩
  intro D hd y hy hh k j hkj _ hs
  exact arcData (h D hd y hy hh) hkj hs

end Arc

end
end Manuscript
