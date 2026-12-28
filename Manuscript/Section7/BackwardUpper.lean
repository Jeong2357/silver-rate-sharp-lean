-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Tail
import Manuscript.Section7.Backward

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Back
variable {D : Data} {κ Y₀ η a : ℝ} {k u v m : ℕ} {ξ : ℕ → ℝ}

lemma firstSmall (hr : run D k v η ξ) (hu : u ∈ Ico k v) :
    ∃ m ∈ Ico u v, ξ m ≤ 1+η ∧ ∀ i ∈ Ico u m, 1+η < ξ i := by
  let S := (Ico u v).filter (fun m => ξ m ≤ 1+η)
  have hv := (mem_Ico.mp hu).2
  have hn : S.Nonempty := ⟨v-1,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hr.1.le⟩⟩
  obtain ⟨h₁,h₂⟩ := mem_filter.mp (S.min'_mem hn)
  refine ⟨_,h₁,h₂,?_⟩
  intro i hi
  obtain ⟨hl,ht⟩ := mem_Ico.mp hi
  exact lt_of_not_ge fun hh => ht.not_ge (min'_le S i (mem_filter.mpr
    ⟨mem_Ico.mpr ⟨hl,ht.trans (mem_Ico.mp h₁).2⟩,hh⟩))

lemma logSumBound (hk : 0 < D.κ) (hh : 2*Y₀ ≤ D.κ) (hm : m < v)
    (hb : ∑ i ∈ Ioo u v, |D.b i| ≤ Y₀) :
    (∑ i ∈ Ioc u m, -log (1-D.b i/D.κ)) ≤ (sumPos D u v + Y₀^2/D.κ)/D.κ := by
  have hs : Ioc u m ⊆ Ioo u v := fun i hi =>
    mem_Ioo.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans_lt hm⟩
  have hl := (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => abs_nonneg (D.b i))).trans hb
  have he (i : ℕ) (hi : i ∈ Ioc u m) : |D.b i / D.κ| ≤ 1/2 := by
    have h := (single_le_sum (f:=fun i => |D.b i|) (fun _ _ => abs_nonneg _) hi).trans hl
    rw [abs_div,abs_of_pos hk,div_le_iff₀ hk]
    linarith
  have h₁ : (∑ i ∈ Ioc u m, D.b i) ≤ sumPos D u v :=
    (sum_le_sum (s:=Ioc u m) (fun i _ => le_max_left (D.b i) 0)).trans
      (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_right _ _))
  have h₂ : ∑ i ∈ Ioc u m, D.b i^2 ≤ Y₀^2 := by
    have ht := sum_sq_le_sq_sum_of_nonneg (s:=Ioc u m) (fun i _ => abs_nonneg (D.b i))
    simp only [sq_abs] at ht
    exact ht.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hl _)
  refine (sum_le_sum (s:=Ioc u m) (fun i hi => logQuadratic _ (he i hi))).trans ?_
  simp only [sum_add_distrib,div_pow,←sum_div,add_div]
  rw [show Y₀^2/D.κ/D.κ = Y₀^2/D.κ^2 by ring]
  exact add_le_add (div_le_div_of_nonneg_right h₁ hk.le) (div_le_div_of_nonneg_right h₂ (sq_nonneg _))

lemma beforeSmall (hr : run D k v η ξ) (hu : u ∈ Ico k v) (hk : 1 < D.κ)
    (hh : 2*Y₀ ≤ D.κ) (hb : ∑ i ∈ Ioo u v, |D.b i| ≤ Y₀) :
    ξ u+D.κ-1 ≤ (D.κ+η)*exp ((sumPos D u v + Y₀^2/D.κ)/D.κ) := by
  obtain ⟨m,hm,he,ht⟩ := firstSmall hr hu
  obtain ⟨hum,hmv⟩ := mem_Ico.mp hm
  have hku := (mem_Ico.mp hu).1
  have hp := zero_lt_one.trans hk
  let f := fun i => log (ξ i+D.κ-1)
  have h₁ (i : ℕ) (hi : i ∈ Ico k v) : 0 < ξ i+D.κ-1 := by linarith [hr.2.1 i hi]
  have heq : f u - f m = ∑ i ∈ Ioc u m, -log (1-D.b i/D.κ) := by
    rw [← telescope f hum]
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
    have ha := h₁ (i-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
    have hs := (hr.2.2 i (mem_Ioo.mpr ⟨by omega,by omega⟩)).1
    rw [saturatedAt (ht (i-1) (mem_Ico.mpr ⟨by omega,by omega⟩)).le] at hs
    have hstep : ξ i+D.κ-1 = (1-D.b i/D.κ)*(ξ (i-1)+D.κ-1) := by
      rw [hs]
      field_simp
      ring
    have hn : 1-D.b i/D.κ ≠ 0 := left_ne_zero_of_mul
      (hstep.symm.trans_ne (h₁ i (mem_Ico.mpr ⟨by omega,by omega⟩)).ne')
    unfold f
    rw [hstep,log_mul hn ha.ne']
    ring
  have hg := logSumBound hp hh hmv hb
  have h₂ := h₁ m (mem_Ico.mpr ⟨by omega,hmv⟩)
  rw [← heq,sub_le_iff_le_add] at hg
  have hs := exp_le_exp.mpr hg
  unfold f at hs
  rw [exp_log (h₁ u hu),exp_add,exp_log h₂,mul_comm] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

lemma expEstimate (hk : 0 < κ) (hy : 0 < Y₀) (hh : 2*Y₀ ≤ κ)
    (ha : 0 ≤ a) (ha' : a ≤ Y₀) (he : 0 ≤ η) :
    (κ+η)*exp ((a+Y₀^2/κ)/κ) ≤ κ+a+5*Y₀^2/κ+3*η := by
  let t := (a+Y₀^2/κ)/κ
  have ht : 0 ≤ t := by unfold t; positivity
  have hu : t ≤ 2*Y₀/κ := by
    have hs : Y₀^2/κ ≤ Y₀ := (div_le_iff₀ hk).mpr (by nlinarith)
    exact div_le_div_of_nonneg_right (by linarith) hk.le
  have h₁ : t ≤ 1 := hu.trans ((div_le_one hk).mpr hh)
  have h₂ := (abs_le.mp (abs_exp_sub_one_sub_id_le (by rwa [abs_of_nonneg ht] : |t| ≤ 1))).2
  have h₃ : exp t ≤ 3 := by nlinarith
  have h₄ : κ*t^2 ≤ 4*Y₀^2/κ := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht hu 2) hk.le).trans_eq
    field_simp
    ring
  have h₅ : κ*t = a+Y₀^2/κ := mul_div_cancel₀ _ hk.ne'
  change (κ+η)*exp t ≤ _
  rw [show 5*Y₀^2/κ=5*(Y₀^2/κ) by ring]
  rw [show 4*Y₀^2/κ=4*(Y₀^2/κ) by ring] at h₄
  linarith [mul_le_mul_of_nonneg_left h₂ hk.le,mul_le_mul_of_nonneg_left h₃ he]
end Back

end
end Manuscript
