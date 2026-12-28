-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.Tiny

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

variable {D : Data} {k j u w : ℕ} {y : ℝ}

lemma sumRange (D : Data) (hv : u ∈ Ico k j) :
    ∑ i ∈ Ioc k u, D.b i ≤ sumPos D k j := by
  apply (sum_le_sum (s:=Ioc k u) (fun i _ => le_max_left (D.b i) 0)).trans
  exact sum_le_sum_of_subset_of_nonneg (fun _ hi => mem_Ioo.mpr
    ⟨(mem_Ioc.mp hi).1,((mem_Ioc.mp hi).2.trans_lt (mem_Ico.mp hv).2)⟩)
    (fun _ _ _ => le_max_right _ _)

lemma peakRange (D : Data) (hkj : k < j) : 0 ≤ peak D k j ∧ peak D k j ≤ sumPos D k j := by
  have h (u : ℕ) : (⨆ _ : u ∈ Ico k j, ∑ i ∈ Ioc k u, D.b i) ≤ sumPos D k j := by
    by_cases hu : u ∈ Ico k j
    · simpa [hu] using sumRange D hu
    simpa [hu] using posSum D k j
  refine ⟨le_ciSup_of_le (f:=fun u => ⨆ _ : u ∈ Ico k j, ∑ i ∈ Ioc k u, D.b i)
    ⟨_,by rintro _ ⟨u,rfl⟩; exact h u⟩ k ?_,ciSup_le h⟩
  simp [hkj]

lemma peakGain (he : negEvent D y k j) :
    peak D k j ≤ sumPos D k j-X y*y^((-1:ℝ)/5) := by
  obtain ⟨w,hw,he⟩ := he
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp he
  obtain ⟨hk,hj⟩ := mem_Ioo.mp hw
  have hs : X y*y^((-1:ℝ)/5) ≤ sumPos D k j :=
    h₁.le.trans ((le_max_left _ _).trans (single_le_sum
      (f:=fun v => max (D.b v) 0) (fun _ _ => le_max_right _ _) hw))
  apply ciSup_le
  intro u
  by_cases hu : u ∈ Ico k j
  · simp only [hu,ciSup_pos]
    have ht := mem_Ico.mp hu
    rcases lt_or_ge u w with h|h
    · have ha : insert w (Ioc k u) ⊆ Ioo k j := by
        intro v hv
        simp at hv ⊢
        omega
      have hb := sum_le_sum_of_subset_of_nonneg (f:=fun v => max (D.b v) 0)
        ha (fun _ _ _ => le_max_right _ _)
      rw [sum_insert (by simp;omega)] at hb
      unfold sumPos
      linarith only [hb,h₁,le_max_left (D.b w) 0,
        sum_le_sum (s:=Ioc k u) (fun i _ => le_max_left (D.b i) 0)]
    have ha : Ioo k w ⊆ Ioc k u := by
      intro v hv; simp at hv ⊢; omega
    have hb : Ioc k u ⊆ Ioo k j := by
      intro v hv; simp at hv ⊢; omega
    have hh := sum_le_sum_of_subset_of_nonneg (f:=fun v => max (D.b v) 0)
      hb (fun _ _ _ => le_max_right _ _)
    have hc := sum_le_sum_of_subset_of_nonneg (f:=fun v => max (-D.b v) 0)
      ha (fun _ _ _ => le_max_right _ _)
    have hd : ∑ i ∈ Ioc k u, D.b i =
        (∑ i ∈ Ioc k u, max (D.b i) 0) - ∑ i ∈ Ioc k u, max (-D.b i) 0 := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl (fun i _ => by cases le_total 0 (D.b i) <;> grind)
    unfold sumPos
    unfold sumNeg at h₂
    linarith only [hh,hc,hd,h₂]
  simpa [hu] using sub_nonneg.mpr hs

end Arc

end
end Manuscript
