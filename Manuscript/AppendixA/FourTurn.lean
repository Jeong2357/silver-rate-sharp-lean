-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourLines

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

lemma length0 (v : Plane) : v 0 ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Arc.normSq];linarith [sq_nonneg (v 1)]

lemma startDot (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g) :
    0 < ⟪x k, Arc.start (Y D y)⟫_ℝ ∧ ⟪x k, Arc.start (Y D y)⟫_ℝ ≤ 800*√(Y D y) := by
  have hw := h.1.1.1
  have hp := zero_lt_one.trans hw
  have hk := mem_Ico.mpr ⟨le_rfl,ho.1⟩
  obtain ⟨_,_,hu,hv⟩ := hx.2.1 _ hk
  have hh := (hx.1.2.1 k hk).1
  rw [Arc.dot]
  change 0 < x k 0*(1/Y D y)+x k 1*1 ∧ x k 0*(1/Y D y)+x k 1*1 ≤ _
  have he := (div_le_iff₀ hp).mpr ((length0 _).trans hu)
  rw [mul_one,← mul_div_assoc,mul_one]
  exact ⟨add_pos (div_pos (hh 0) hp) (hh 1),by linarith [Real.le_sqrt_of_sq_le (show (1:ℝ)^2 ≤ Y D y by linarith)]⟩

lemma turnBound (h : zone D y) (ho : ordinaryInput D y k j)
    (hx : planar D y k j x g) (hb : valid b D y k j (ζ₀ y (Λ D y)) s)
    (he : t^2*(b.x k*ζ₀ y (Λ D y)) = (D.b j-1)*⟪x k,Arc.start (Y D y)⟫_ℝ) :
    t^2 ≤ 1000000*√(Y D y)/ζ₀ y (Λ D y) ∧ 1000000*√(Y D y)/ζ₀ y (Λ D y) ≤ eps D y^2 := by
  obtain ⟨_,_,hj,_,hz,_⟩ := sizes h ho
  have hr := (rampBounds h ho hb (mem_Ico.mpr ⟨le_rfl,ho.1⟩)).1
  obtain ⟨hp,hu⟩ := startDot h ho hx
  have hw := zero_lt_one.trans hj
  have hl : 0 < Λ D y := by linarith [h.2.2.1]
  constructor
  · rw [le_div_iff₀ hz]
    apply le_of_mul_le_mul_left _ (show 0 < b.x k by linarith)
    have hh := mul_le_mul_of_nonneg_right hr (sqrt_nonneg (Y D y))
    linarith only [hh,hp,he,mul_le_mul_of_nonneg_left hu hw.le,
      mul_nonneg hw.le (sqrt_nonneg (Y D y))]
  rw [div_le_iff₀ hz,eps,ζ₀]
  field_simp
  exact h.2.2.2

lemma turnChoice (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) :
    ∃ t > 0, t ≤ eps D y ∧ (block D y j x g a b t).turn k j := by
  obtain ⟨_,_,hj,_,hz,_⟩ := sizes h ho
  obtain ⟨hp,hu⟩ := startDot h ho hx
  have hk := mem_Ico.mpr ⟨le_rfl,ho.1⟩
  have hr := (rampBounds h ho hb hk).1
  have hw := zero_lt_one.trans hj
  have h₁ : 0 < b.x k := by linarith
  let d := ⟪x k,Arc.start (Y D y)⟫_ℝ
  let t := √((D.b j-1)*d/(b.x k*ζ₀ y (Λ D y)))
  have h₂ := mul_pos h₁ hz
  have ht := div_pos (mul_pos (sub_pos.mpr hj) hp) h₂
  have ht' : 0 < t := sqrt_pos.mpr ht
  have he : t^2*(b.x k*ζ₀ y (Λ D y)) = (D.b j-1)*d :=
    (div_eq_iff h₂.ne').mp (sq_sqrt ht.le).symm |>.symm
  refine ⟨t,ht',?_,?_⟩
  · have hu' := turnBound h ho hx hb he
    exact le_of_sq_le_sq (hu'.1.trans hu'.2) (scale h).2.2.2.2.1.le
  change ⟪vector (extend D y j x k) _ _,vector (extend D y j x j) _ _⟫_ℝ = 0
  rw [dot,extend,if_neg ho.1.ne,extend,if_pos rfl,ha.1,hb.1,real_inner_smul_right]
  unfold d at he
  linarith only [he]

end Four

end
end Manuscript
