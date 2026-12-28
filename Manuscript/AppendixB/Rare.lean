-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Families

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {y : ℝ} {T : Finset ℕ} {i : ℕ}

lemma bigValid {a : ℕ × ℕ} (ha : a ∈ bigSteps D y i) :
    a.1 < a.2 ∧ a.2 ≤ i ∧ long D y (Ioc a.1 a.2) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  obtain ⟨hj,h⟩ := mem_filter.mp hj
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  have he : Ioc (j-1) j = {j} := by ext k; simp; omega
  refine ⟨Nat.sub_lt hj (by decide),hj',?_⟩
  unfold long
  dsimp
  rw [he,sum_singleton]
  exact h.trans_le (le_abs_self _)

lemma bigDisj {a b : ℕ × ℕ}
    (ha : a ∈ bigSteps D y i) (hb : b ∈ bigSteps D y i) (hn : a ≠ b) :
    Disjoint (Ioc a.1 a.2) (Ioc b.1 b.2) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  obtain ⟨k,_,rfl⟩ := mem_image.mp hb
  apply disjoint_left.mpr
  intro u hj hk
  simp at hj hk hn
  omega

theorem rareEstimate : rare := by
  intro B hb
  obtain ⟨C,hC,y₀,_,M,_,he⟩ := exceptional B hb
  refine ⟨2*C,by positivity,max 2 y₀,by simp,max 16 M,by simp,?_⟩
  intro D hd y hy hh T _
  obtain ⟨_,hY,_⟩ := sizeLambda hd.2.2.1 hd.2.1
    ((le_max_left _ _).trans hd.2.2.2.2.1.2.1) ((le_max_left _ _).trans hy) hh
  specialize he D (weakenStd hd (le_max_right _ _)) y ((le_max_right _ _).trans hy) hh
  have hi := he (intervals D y T) (by
    intro i _ a ha
    obtain ⟨hl,h⟩ := intervalMem.mp ha
    refine ⟨longLt hY hl,?_,hl⟩
    rcases h with ⟨h,_⟩|rfl
    · exact keptLe h
    · exact le_rfl) (fun _ _ _ ha _ hb => intervalsDisj ha hb)
  have hj := he (bigSteps D y) (fun _ _ _ ha => bigValid ha) (fun _ _ _ ha _ hb => bigDisj ha hb)
  rw [show 2*C*D.mass*X y^(-r)*errorTerm D y =
      C*D.mass*X y^(-r)*errorTerm D y+C*D.mass*X y^(-r)*errorTerm D y by ring]
  apply le_trans _ (add_le_add hi hj)
  unfold Data.avg expectation
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hd.2.2.2.2.2.1.1.1 i)
  dsimp only
  rw [intervalsCard hY]
  unfold bigSteps
  rw [card_image_of_injOn (by intro x _ z _ e; exact congrArg Prod.snd e),Nat.cast_add]
  linarith only [muNonneg hY (Ioc 0 i.val)]

end
end Manuscript
