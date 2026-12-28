-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.FirstSigns

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma rightSize {u : Split} (h : u.valid D y) (hy : 1000^50 ≤ y) (hk : 0 < u.k) :
    X y < D.b u.k ∧ sumPos D u.k u.j ≤ 5/2*D.b u.k := by
  obtain ⟨⟨he,hj,ha,hb,hc,hj',_⟩,_,⟨_,_,hg⟩,_⟩ := h
  rw [← he] at hg
  have hjk := ((ha.trans hb).trans hc).trans hj'
  have hn := (mem_Icc.mp (mem_filter.mp hj).1).2
  obtain ⟨hv,hu⟩ := mem_filter.mp (Geometry.cutMember hj he hk.ne')
  have hx : 0 < X y := exp_pos _
  obtain ⟨hy',_,hm,_⟩ := Geometry.small hy
  have hp : X y*margin y < D.b u.k := by nlinarith
  have hr := (hg u.k (mem_Icc.mpr ⟨le_rfl,hjk.le⟩) hp).1
  have h₁ := (Geometry.balance hy' hv hp hr).2.1
  have h₂ : u.j ≤ afterCut D u.k := by
    by_contra! hl
    have ht := after_gt (D:=D) (mem_Icc.mp hv).2
    exact (hu.trans (next_val (hl.le.trans hn))).not_ge
      (Geometry.inside hj he _ (mem_Ioo.mpr ⟨ht,hl⟩))
  refine ⟨hu,le_trans (sum_le_sum_of_subset_of_nonneg (Ioo_subset_Ioo_right h₂)
    (fun _ _ _ => le_max_right _ _)) ?_⟩
  change sumPos D u.k (afterCut D u.k) ≤ _
  have he' := (Geometry.facts hy).2.2.1
  linarith [(abs_le.mp h₁).2,mul_le_mul_of_nonneg_right
    (by linarith [rhoPrecise.2] : rho+Geometry.err y ≤ 5/2) hr.1.le]

lemma earlySize (h : fine D y A a) (hl : i < a.u.b) (v : Fin 5) :
    1 ≤ |a.G D (a.phase i) v| := by
  by_cases hv : v = 0
  · simp [hv,gZero]
  have hh : 2 ≤ |ideal (a.phase i) v| := by
    unfold Five.phase
    rw [if_pos hl]
    split <;> fin_cases v <;> first | contradiction | (simp [ideal] <;> nlinarith [rho_gt_two,rho_sq,le_abs_self rho])
  have ht := (abs_abs_sub_abs_le _ _).trans (closeG h (a.phase i) v)
  linarith [abs_le.mp ht]

lemma zCharged (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j)
    (hl : i < a.u.b) (v : Fin 5) :
    |a.z D y i v| ≤ a.g D y i v * a.z D y i v := by
  have hc := h.1.1.1.1.2.2.2.2.1
  have ht := mem_Ico.mpr ⟨(mem_Ico.mp hi).1,hl.trans hc⟩
  obtain ⟨l,he⟩ := beforeLast h.1.1 ht
  by_cases hz : a.z D y i v = 0
  · simp [hz]
  have hg : a.g D y i v = a.G D (a.phase i) v := by
    rw [he]
    by_cases hm : point a.u l ∈ subsets a.u v
    · obtain ⟨h₁,h₂⟩ := selected h.1.1 ht l he v hm
      rw [h₁,le_antisymm (mixRange h.1.1 ht l he).2 (not_lt.mp (fun hc => hz (h₂ hc))),one_mul]
    exact full h.1 ht l he v hm
  have hp := (bounds h.1 hi v).1
  rw [hg,zEq (mem_Ico.mp hi).2,abs_mul,abs_of_nonneg hp]
  have ha := earlySize h hl v
  have hu := mul_le_mul_of_nonneg_left ha (abs_nonneg (a.G D (a.phase i) v))
  rw [mul_one,← sq,sq_abs] at hu
  linarith only [mul_le_mul_of_nonneg_left hu hp]

lemma zSum (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j) (hl : i < a.u.b) :
    999/1000*signed (a.z D y i) ≤ sumPos D a.u.k a.u.j *
      weighted (a.init D y) (a.g D y i) (a.z D y i) := by
  rw [signed,weighted,mul_sum,mul_sum]
  apply sum_le_sum
  intro v _
  have he := zCharged h hi hl v
  have ht := mul_le_mul (scaleRange h v).1 he (abs_nonneg _)
    (show 0 ≤ scale a D y v by linarith [(scaleRange h v).1])
  have h₁ := le_abs_self (signs v*a.z D y i v)
  rw [abs_mul,show |signs v| = 1 by fin_cases v <;> norm_num [signs],one_mul] at h₁
  unfold scale at ht
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [mul_le_mul_of_nonneg_left ht (betaPos v).le,
    mul_le_mul_of_nonneg_left h₁ (betaPos v).le]

end SeqFive

end
end Manuscript
