-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Children

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Geometry

theorem structureData : central fun D y =>
  ∀ j ∈ cuts D y, ∀ k, k = prev (cuts D y) j → G2 D y k j → G3 D y k j →
  sumPos D k j ≤ 6*X y ∧ ∃ u : Split, u.j = j ∧ u.pivots D y ∧ u.shape D y 20 := by
  intro B _
  refine ⟨1000^50,by norm_num,1,le_rfl,?_⟩
  intro D _ t _ y hy j hj k hk h₂ h₃
  obtain ⟨he,v,hv,hv₁,hv₂,hv₃,⟨a,ha⟩,b,hb⟩ := firstPeak hy.1 hj hk h₂ h₃
  obtain ⟨hav,ha₁,ha₂,ha₃,ha₄,ha₅,h₁,h₂'⟩ := ha
  obtain ⟨hbv,hb₁,hb₂,hb₃,hb₄,hb₅,h₃',h₄⟩ := hb
  obtain ⟨hka,hav'⟩ := mem_Ioo.mp hav
  obtain ⟨hvb,hbj⟩ := mem_Ioo.mp hbv
  have hh := (Runs.threshold (l:=1) (by decide) y)
  rw [pow_one] at hh
  have hv₄ := hh.trans_lt hv₃
  have other (i : ℕ) (hi : i ∈ Ioo k j) (hia : i ≠ a) (hiv : i ≠ v) (hib : i ≠ b) :
      D.b i < X y/rho^2 := by
    obtain ⟨h₅,h₆⟩ := mem_Ioo.mp hi
    rcases lt_or_gt_of_ne hiv with h|h
    · rcases lt_or_gt_of_ne hia with h'|h'
      · exact h₁.2.2 i (mem_Ioo.mpr ⟨h₅,h'⟩)
      exact h₂'.2.2 i (mem_Ioo.mpr ⟨h',h⟩)
    rcases lt_or_gt_of_ne hib with h'|h'
    · exact h₃'.2.2 i (mem_Ioo.mpr ⟨h,h'⟩)
    exact h₄.2.2 i (mem_Ioo.mpr ⟨h',h₆⟩)
  refine ⟨he,⟨k,a,v,b,j⟩,rfl,⟨hk,hj,hka,hav',hvb,hbj,?_,?_⟩,?_⟩
  · change (Ioo k j).filter (fun i => X y/rho < D.b i) = {v}
    ext i
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hi,h⟩
      by_contra hn
      exact (other i hi (by rintro rfl; linarith) hn (by rintro rfl; linarith)).not_ge (hh.trans h.le)
    rintro rfl
    exact ⟨hv,hv₃⟩
  · change (Ioo k j).filter (fun i => X y/rho^2 < D.b i) = {a,v,b}
    ext i
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hi,h⟩
      by_contra! hn
      exact h.not_ge (other i hi hn.1 hn.2.1 hn.2.2).le
    rintro (rfl|rfl|rfl)
    · exact ⟨mem_Ioo.mpr ⟨hka,by omega⟩,ha₁⟩
    · exact ⟨hv,hv₄⟩
    exact ⟨mem_Ioo.mpr ⟨by omega,hbj⟩,hb₁⟩
  refine ⟨ha₅,hb₅,?_,ha₃,ha₄,hv₁,hv₂,hb₃,hb₄⟩
  intro e h
  simp only [Split.intervals,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact ⟨h₁.1,h₁.2.1⟩
  · exact ⟨h₂'.1,h₂'.2.1⟩
  · exact ⟨h₃'.1,h₃'.2.1⟩
  exact ⟨h₄.1,h₄.2.1⟩
theorem structureLemma : SplitGeometry := ⟨20,by norm_num,structureData⟩

end Geometry

end
end Manuscript
