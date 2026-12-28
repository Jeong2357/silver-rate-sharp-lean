-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.CentralScale

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Back
variable {D : Data} {B M y t η : ℝ} {k j v u : ℕ}

lemma scalarRun (hd : D.std B M) (ht : star t D.H) (hy : (1000:ℝ)^50 ≤ y) (hy' : y ≤ t)
    (h₁ : ¬long D y (Ioc k j)) (h₂ : G2 D y k j) (h₄ : G4 D y k j)
    (hkv : k < v) (hvj : v ≤ j) (he : 0 ≤ η) (he' : η ≤ P D y) :
    ∃ ξ, run D k v η ξ ∧ ∀ i ∈ Ico k v,
      sumPos D i v-9*δ y*X y ≤ ξ i ∧ ξ i ≤ sumPos D i v+9*P D y := by
  obtain ⟨hp,hκ,hp₂,hp₁,h₃,h₅⟩ := sizeY hd ht hy hy'
  have hk := hd.1
  have hk' := zero_lt_one.trans hk
  have hbound (i : ℕ) (hi : i ∈ Ioo k v) : D.b i < D.κ := by
    have hh := (le_abs_self _).trans (shortBound h₁
      (mem_Ioc.mpr ⟨(mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2.le.trans hvj⟩))
    linarith
  obtain ⟨ξ,hr⟩ := construct hk.le he hkv hbound
  refine ⟨ξ,hr,?_⟩
  intro u hu
  obtain ⟨hku,huv⟩ := mem_Ico.mp hu
  have hs := absSum h₁ hku hvj
  have hh : sumPos D u v ≤ Y D y := by
    apply le_trans _ hs
    exact sum_le_sum fun _ _ => max_le (le_abs_self _) (abs_nonneg _)
  have hδ : 0 < δ y*X y := by linarith
  constructor
  · let J := (Ioo u v).filter fun i => X y*margin y < D.b i
    rcases J.eq_empty_or_nonempty with hJ|hJ
    · have hm : sumPos D u v ≤ δ y*X y := by
        by_contra! h
        obtain ⟨i,hi,hi'⟩ := Geometry.largePeak h₂ hku hvj h (Geometry.small hy).1
        have hh : i ∈ J := mem_filter.mpr ⟨hi,hi'⟩
        simp [hJ] at hh
      linarith [hr.2.1 u hu]
    let w := J.max' hJ
    have hw : w ∈ J := max'_mem J hJ
    obtain ⟨hw',hb⟩ := mem_filter.mp hw
    obtain ⟨huw,hwv⟩ := mem_Ioo.mp hw'
    have hwi : w ∈ Ioo k v := mem_Ioo.mpr ⟨by omega,hwv⟩
    have hwi' : w ∈ Ioo k j := mem_Ioo.mpr ⟨by omega,by omega⟩
    have h₆ := partialLower hr hk.le he hku hw' (by linarith) (hbound w hwi)
    have h₇ : (D.b w)^2/D.κ ≤ P D y := by
      have hm := shortBound h₁ (mem_Ioc.mpr ⟨show k < w by omega, show w ≤ j by omega⟩)
      have hpos : 0 < D.b w := by linarith
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hpos.le
        ((le_abs_self _).trans hm) 2) hk'.le).trans hp₂
    have h₈ : sumNeg D u w ≤ X y*margin y := by
      apply le_trans _ (h₄ w hwi' hb)
      exact sum_le_sum_of_subset_of_nonneg (Ioo_subset_Ioo_left hku) (fun _ _ _ => le_max_right _ _)
    have h₉ : sumPos D w v ≤ δ y*X y := by
      by_contra! h
      obtain ⟨i,hi,hi'⟩ := Geometry.largePeak h₂ (hku.trans huw.le) hvj h (Geometry.small hy).1
      obtain ⟨hwi,hiv⟩ := mem_Ioo.mp hi
      have hiJ : i ∈ J := mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega,hiv⟩,hi'⟩
      exact hwi.not_ge (le_max' J i hiJ)
    rw [splitMass D hw' (by linarith),signedSum]
    linarith
  · have h := beforeSmall hr hu hk hκ hs
    have h' := expEstimate hk' hp hκ (posSum D u v) hh he
    rw [show 5*Y D y^2/D.κ = 5*(Y D y^2/D.κ) by ring] at h'
    linarith

theorem scalarLemma : ScalarPaths := by
  refine ⟨9,by norm_num,?_⟩
  intro B _
  refine ⟨1000^50,by norm_num,1,le_rfl,?_⟩
  intro D hd t ht y hy U hU v hv
  obtain ⟨⟨hk,hj,hka,hab,hbc,hcj,_⟩,_,⟨⟨h₁,_⟩,h₂,_⟩,h₄⟩ := hU
  rw [← hk] at h₁ h₂ h₄
  have hkv : U.k < v ∧ v ≤ U.j := by
    simp only [mem_insert,mem_singleton] at hv
    omega
  let η := if v = U.j then P D y else 0
  have hp := (sizeY hd ht hy.1 hy.2).2.2.2.1
  have he : 0 ≤ η ∧ η ≤ P D y := by unfold η;split <;> constructor <;> linarith
  obtain ⟨ξ,hr,hh⟩ := scalarRun hd ht hy.1 hy.2 h₁ h₂ h₄ hkv.1 hkv.2 he.1 he.2
  exact ⟨ξ,hr.1,fun i hi => (hr.2.2 i hi).1,fun i hi => ⟨hr.2.1 i hi,hh i hi⟩⟩

end Back

end
end Manuscript
