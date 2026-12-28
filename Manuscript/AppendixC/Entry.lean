-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Match

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

variable {u : Split} {v : ℕ} {C : ℝ}
lemma entryWitness (hy : 1000^50 ≤ y) (hu : u.valid D y) (hs : u.shape D y 20)
    (hv : v ∈ Ioc u.k u.j) (ht : X y/rho^2 < D.b v) :
    ∃ w ∈ Ioo u.k v, X y/100 ≤ D.b w ∧ sumNeg D u.k w ≤ X y*margin y := by
  obtain ⟨⟨he,_,ha,hb,hc,hj,hl,hm⟩,_,_,hg⟩ := hu
  obtain ⟨hk,hu⟩ := mem_Ioc.mp hv
  have h₁ : u.a ≤ v := by
    rcases hu.eq_or_lt with rfl|hv'
    · omega
    have hh : v ∈ ({u.a,u.b,u.c} : Finset ℕ) := by
      rw [← hm]
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨hk,hv'⟩,ht⟩
    simp at hh
    omega
  have h₂ : X y/rho < D.b u.b := by
    have hh := mem_singleton_self u.b
    rw [← hl] at hh
    exact (mem_filter.mp hh).2
  obtain ⟨_,w,hw,_,hq⟩ := hs.2.2.1 (u.k,u.a) (by simp [Split.intervals])
  change w ∈ Ioo u.k u.a at hw
  have hx : 0 < X y := exp_pos _
  have hp : 0 < rho := by linarith [rho_gt_two]
  have hh : X y/18 ≤ D.b u.b/rho^2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    rw [div_lt_iff₀ hp] at h₂
    have hb' : 0 < D.b u.b := pos_of_mul_pos_left (hx.trans h₂) hp.le
    have hr : rho ≤ 3 := by nlinarith [rho_sq]
    nlinarith [mul_le_mul_of_nonneg_left (show rho^2 ≤ 6 by nlinarith [rho_sq]) hx.le,
      mul_le_mul_of_nonneg_left hr hb'.le]
  obtain ⟨hy',_,h₃,_⟩ := Geometry.small hy
  have hm' : y^((-2:ℝ)/5) ≤ margin y := rpow_le_rpow_of_exponent_le hy' (by norm_num)
  have h₄ : X y/100 ≤ D.b w := by
    have h₅ := mul_le_mul_of_nonneg_right (hm'.trans h₃)
      (div_pos ((div_pos hx hp).trans h₂) (pow_pos hp 2)).le
    linarith [(abs_le.mp hq).1]
  rw [← he] at hg
  have hn := mem_Ioo.mp hw
  exact ⟨w,mem_Ioo.mpr ⟨by omega,by omega⟩,h₄,
    hg _ (mem_Ioo.mpr ⟨by omega,by omega⟩) (by nlinarith)⟩

lemma startRange (hy : 1000^50 ≤ y) (hc : 0 < C) (hC : (100000*C)^5 ≤ y)
    (hl : Λ D y = y^8) (hu : u.valid D y) (hs : u.shape D y 20) (hk : 0 < u.k)
    (hv : v ∈ Ioc u.k u.j) (ht : X y/rho^2 < D.b v) {b : Block} (hb : firstBounds D y C u.k v b) :
    X y/200 ≤ ‖b.x u.k‖ ∧ ‖b.x u.k‖ ≤ 3*D.b u.k := by
  obtain ⟨w,hw,hw',hh⟩ := entryWitness hy hu hs hv ht
  have hy' : 1000 ≤ y := le_trans (by norm_num) hy
  have hp : 0 < y := by linarith
  have hx : 1000 < X y := by unfold X;linarith [add_one_le_exp y]
  have ht' : 100000*C ≤ y^((1:ℝ)/5) := by
    have ht' := rpow_le_rpow (by positivity) hC (by norm_num : (0:ℝ) ≤ 1/5)
    rw [← rpow_natCast_mul (by positivity : 0 ≤ 100000*C)] at ht'
    norm_num at ht';exact ht'
  have hmc : C*margin y ≤ 1/100000 := by
    rw [margin,show (-1:ℝ)/5= -(1/5) by ring,rpow_neg hp.le,← div_eq_mul_inv,
      div_le_div_iff₀ (rpow_pos_of_pos hp _) (by norm_num)]
    linarith
  constructor
  · linarith [hb.2.2 w hw (by linarith),mul_le_mul_of_nonneg_left hh hc.le,
      mul_le_mul_of_nonneg_right hmc (by linarith : 0 ≤ X y)]
  obtain ⟨hj,hs'⟩ := rightSize hu hy hk
  have hh₁ : y^((1:ℝ)/5) ≤ y := by
    simpa using rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y) (by norm_num : (1:ℝ)/5 ≤ 1)
  have hh₂ : y ≤ Λ D y := hl.symm ▸ (le_self_pow₀ (by linarith) (by decide))
  have h₁ : C/y ≤ 1/100 := (div_le_iff₀ hp).mpr (by linarith)
  have h₂ := (div_le_div_of_nonneg_left hc.le hp hh₂).trans h₁
  have h₃ : P D y ≤ D.b u.k/100 :=
    div_le_div₀ (by linarith) hj.le (by norm_num) (by linarith)
  have h₄ : sumPos D u.k v ≤ sumPos D u.k u.j :=
    sum_le_sum_of_subset_of_nonneg (Ioo_subset_Ioo_right (mem_Ioc.mp hv).2)
      (fun _ _ _ => le_max_right _ _)
  have hw₀ : 0 ≤ P D y := div_nonneg (by linarith) (by linarith)
  apply hb.2.1.trans
  linarith [mul_le_mul_of_nonneg_right (show 1+C/y+C/Λ D y ≤ 102/100 by linarith)
    (add_nonneg (posSum D u.k v) (div_nonneg hw₀ (by norm_num : (0:ℝ) ≤ 6)))]

end SeqFive

end
end Manuscript
