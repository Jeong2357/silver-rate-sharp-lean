-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourInner

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Four
open Join
variable {D : Data} {y B M s t ζ : ℝ} {i j k l w : ℕ}
variable {x g : ℕ → Plane} {a b : Line}

lemma small
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (ht' : t ≤ eps D y) : (block D y j x g a b t).small D y k j := by
  have hl : 0 < Λ D y := by linarith [h.2.2.1]
  have hw := zero_lt_one.trans h.1.1.1
  have hj := zero_lt_one.trans (sizes h ho).2.2.1
  have hm : 500*Y D y ≤ Λ D y^6*‖(block D y j x g a b t).x k‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (firstSize h ho hx ha hb ht ht').2.1
      (pow_nonneg hl.le 6))
    rw [eps,Y]
    field_simp
    nlinarith only [hj,(sizes h ho).1,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) h.2.2.1 2) hj.le]
  intro i hi
  obtain ⟨hu,hv,hz,hρ,_⟩ := inners h ho hx ha hb ht ht' hi
  have hh := mul_le_mul_of_nonneg_right hm (norm_nonneg ((block D y j x g a b t).x k))
  rw [mul_assoc (Λ D y^6),← sq] at hh
  refine ⟨⟨hz,(real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right hρ
    (norm_nonneg _)).trans hh)⟩,hu,?_⟩
  rw [le_div_iff₀ hw,mul_comm _ (Y D y)]
  apply le_trans _ hh
  rw [mul_comm (500:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hv.trans (by norm_num)) (norm_nonneg _))) hw.le

lemma firstInners
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (ht' : t ≤ eps D y) (hi : i ∈ Ico k j) :
    ⟪(block D y j x g a b t).g i,(block D y j x g a b t).x k⟫_ℝ ∈ Set.Icc 0 (1000000000*‖(block D y j x g a b t).x k‖) ∧
    ⟪(block D y j x g a b t).z i,(block D y j x g a b t).x k⟫_ℝ ∈ Set.Icc 0 (‖(block D y j x g a b t).x k‖*(block D y j x g a b t).q i+1000000000*(X y)^2/(Λ D y)^4) := by
  obtain ⟨hu,hv,hz,_,hh⟩ := inners h ho hx ha hb ht ht' hi
  exact ⟨⟨hu,(real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hv.trans (by norm_num)) (norm_nonneg _))⟩,hz,hh⟩

end Four

end
end Manuscript
