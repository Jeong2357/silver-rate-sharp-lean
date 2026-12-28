-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveUpdate

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma unique {u v : Split} (hu : u.pivots D y) (hv : v.pivots D y) (hj : v.j = u.j) :
    v = u := by
  obtain ⟨hu₀,_,hu₁,hu₂,hu₃,hu₄,hu₅,hu₆⟩ := hu
  obtain ⟨hv₀,_,hv₁,hv₂,hv₃,hv₄,hv₅,hv₆⟩ := hv
  have hk : v.k = u.k := by rw [hv₀,hj,hu₀]
  rw [hk,hj,hu₅] at hv₅
  rw [hk,hj,hu₆] at hv₆
  have hb := singleton_inj.mp hv₅
  have ha : u.a ∈ ({v.a,v.b,v.c} : Finset ℕ) := hv₆ ▸ (mem_insert_self _ _)
  have hc : u.c ∈ ({v.a,v.b,v.c} : Finset ℕ) := by rw [← hv₆]; simp
  simp at ha hc
  have he : v.a = u.a := by omega
  have hf : v.c = u.c := by omega
  cases u;cases v;simp_all

def precise (D : Data) (y A : ℝ) (a : Five) :=
  a.valid D y A ∧ a.u.shape D y 20 ∧
  (1000:ℝ)^50 ≤ y ∧ 0 < A ∧ 1 ≤ P D y ∧ 2*P D y ≤ δ y*X y ∧
  (A+100)*δ y ≤ 1/10000

lemma precision (ha : 0 < A) : forFive (fun D y a => precise D y A a) A := by
  intro B hb
  obtain ⟨s,hs,M,hm,h⟩ := Geometry.structureData B hb
  refine ⟨max s (max (1000^50) ((10000*(A+100))^50)),hs.trans (le_max_left _ _),M,hm,?_⟩
  intro D hd t ht y hy a hv
  obtain ⟨hy',hy₀,hy₁⟩ := (and_congr_right (fun _ => max_le_iff)).mp (max_le_iff.mp hy.1)
  have hu := hv.1.1
  obtain ⟨_,⟨_,h₂,h₃⟩,_⟩ := hv.1.2
  rw [← hu.1] at h₂ h₃
  obtain ⟨_,u,hj,hu',hz⟩ := h D hd t ht y ⟨hy',hy.2⟩ _ hu.2.1 _ hu.1 h₂ h₃
  rw [unique hu hu' hj] at hz
  obtain ⟨_,_,_,hp,hp',he⟩ := Back.sizeY hd ht hy₀ hy.2
  refine ⟨hv,hz,hy₀,ha,hp,hp'.trans he,?_⟩
  have hq := rpow_le_rpow (by positivity) hy₁ (by norm_num : (0:ℝ) ≤ 1/50)
  rw [← rpow_natCast_mul (by positivity : 0 ≤ 10000*(A+100))] at hq
  norm_num at hq
  unfold δ
  have hp₀ := rpow_pos_of_pos (by linarith : 0 < y) ((1:ℝ)/50)
  rw [show (-1:ℝ)/50 = -(1/50) by ring,rpow_neg (by linarith : 0 ≤ y),← div_eq_mul_inv,
    div_le_div_iff₀ hp₀ (by norm_num)]
  linarith

lemma pivotCost (h : precise D y A a) (hm : i ∈ ({a.u.a,a.u.b,a.u.c} : Finset ℕ)) :
    X y/6 < D.b i ∧ D.b i ≤ X y ∧ Geometry.balanced D y i := by
  obtain ⟨hv,_,hy,_⟩ := h
  obtain ⟨he,hj,_,_,_,_,_,hh⟩ := hv.1.1
  rw [← hh] at hm
  obtain ⟨hi,hr⟩ := mem_filter.mp hm
  have hx : 0 < X y := exp_pos _
  have h₁ : X y/6 < D.b i := lt_of_le_of_lt
    (div_le_div_of_nonneg_left hx.le (by have := rho_gt_two; positivity : 0 < rho^2)
      (by nlinarith [rho_sq])) hr
  obtain ⟨hy',_,ht,_⟩ := Geometry.small hy
  have h₂ : X y*margin y < D.b i := by nlinarith
  have h₃ := hv.1.2.2.1.2.2
  rw [← he] at h₃
  have hn := (mem_Icc.mp (mem_filter.mp hj).1).2
  have hu := mem_Ioo.mp hi
  exact ⟨h₁,Geometry.inside hj he i hi,Geometry.balance hy' (mem_Icc.mpr ⟨by omega,by omega⟩)
    h₂ (h₃ _ (mem_Icc.mpr ⟨by omega,by omega⟩) h₂).1⟩

end SeqFive

end
end Manuscript
