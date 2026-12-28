-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourNorm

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

lemma gradBound (h : zone D y) (hx : planar D y k j x g) (hi : i ∈ Ico k j) :
    ‖g i‖ ≤ 3 := by
  exact (Arc.normK h.1.1.1 (hx.1.2.1 _ hi).2.1).trans (by linarith [(Arc.switchBounds h.1.1).2.1])

lemma innerPos {u v : Plane} (hu : ∀ m, 0 ≤ u m) (hv : ∀ m, 0 ≤ v m) :
    0 ≤ ⟪u,v⟫_ℝ := by
  rw [Arc.dot]; exact add_nonneg (mul_nonneg (hu _) (hv _)) (mul_nonneg (hu _) (hv _))

lemma inners
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (ht' : t ≤ eps D y) (hi : i ∈ Ico k j) :
    0 ≤ ⟪(block D y j x g a b t).g i,(block D y j x g a b t).x k⟫_ℝ ∧ ‖(block D y j x g a b t).g i‖ ≤ 5 ∧
    0 ≤ ⟪(block D y j x g a b t).z i,(block D y j x g a b t).x k⟫_ℝ ∧ ‖(block D y j x g a b t).z i‖ ≤ 500*Y D y ∧
    ⟪(block D y j x g a b t).z i,(block D y j x g a b t).x k⟫_ℝ ≤ ‖(block D y j x g a b t).x k‖*(block D y j x g a b t).q i+1000000000*(X y)^2/(Λ D y)^4 := by
  have hk := mem_Ico.mpr ⟨le_rfl,ho.1⟩
  obtain ⟨_,hw,hp,hl,he,he',_,heq⟩ := scale h
  have hp' := zero_lt_one.trans_le hl
  obtain ⟨ha₀,ha₁,_⟩ := scaled h ho ha he le_rfl hk
  obtain ⟨hb₀,hb₁,_⟩ := scaled h ho hb ht ht' hk
  obtain ⟨_,_,ha₂,ha₃,ha₄,ha₅⟩ := scaled h ho ha he le_rfl hi
  obtain ⟨_,_,hb₂,hb₃,hb₄,hb₅⟩ := scaled h ho hb ht ht' hi
  have hu := (hx.1.2.1 _ hk).1
  have hu' : ∀ m, 0 ≤ x k m := fun m => (hu m).le
  have hg := gradBound h hx hi
  have hz := (hx.2.1 _ hi).2.2.1
  have hq := (charges h ho hx ha hb t hi).1
  have hw' := zero_lt_one.trans hw
  have hsize := (firstSize h ho hx ha hb ht ht').1
  have hc : ⟪x i-g i,x k⟫_ℝ ≤ ‖(block D y j x g a b t).x k‖*(block D y j x g a b t).q i := by
    rw [real_inner_comm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul hsize
      ((le_add_of_nonneg_right (by positivity)).trans hq) (norm_nonneg _) (norm_nonneg _))
  have hd : 36*(P D y/Λ D y)*(36*(P D y/Λ D y))*2 ≤
      1000000000*(X y)^2/(Λ D y)^4 := by
    unfold P
    field_simp
    nlinarith [sq_nonneg (X y)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · dsimp only [block];erw [dot,extend,if_neg ho.1.ne]
    exact add_nonneg (add_nonneg (innerPos (Arc.nonneg (hx.1.2.1 _ hi).2.1) hu')
      (mul_nonneg ha₄ ha₀)) (mul_nonneg hb₄ hb₀)
  · apply (vectorSize _ _ _).2.2.trans
    rw [abs_of_nonneg ha₄,abs_of_nonneg hb₄];linarith
  · dsimp only [block];erw [dot,extend,if_neg ho.1.ne]
    exact add_nonneg (add_nonneg (innerPos (hx.2.1 _ hi).1 hu')
      (mul_nonneg ha₂ ha₀)) (mul_nonneg hb₂ hb₀)
  · apply (vectorSize _ _ _).2.2.trans
    rw [abs_of_nonneg ha₂,abs_of_nonneg hb₂]
    have ht₁ : P D y/Λ D y ≤ Y D y := heq ▸ mul_le_of_le_one_left hw'.le he'
    linarith [norm_sub_le (x i) (g i)]
  apply le_trans _ (add_le_add hc hd)
  dsimp only [block];erw [dot,extend,if_neg ho.1.ne]
  linarith only [mul_le_mul ha₃ ha₁ ha₀ (by positivity),mul_le_mul hb₃ hb₁ hb₀ (by positivity)]

end Four

end
end Manuscript
