-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourSmall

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

lemma enough (h : zone D y) (ho : ordinaryInput D y k j) :
    36*ζ₀ y (Λ D y)*Λ D y^6 ≤ (D.b j)^2/(3000*Y D y) := by
  have hl : 0 < Λ D y := by linarith [h.2.2.1]
  have hx : 0 < X y := exp_pos _
  rw [ζ₀,Y]
  field_simp
  linarith only [pow_le_pow_left₀ hx.le (sizes h ho).1 2,
    mul_le_mul_of_nonneg_right h.2.2.1 (sq_nonneg (D.b j)),sq_nonneg (D.b j)]

lemma endDot
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (hi : i ∈ Ico k j) :
    ⟪(block D y j x g a b t).z i,(block D y j x g a b t).x j⟫_ℝ ≤ 36*t^2*Y D y*ζ₀ y (Λ D y) ∧
    ⟪(block D y j x g a b t).g i,(block D y j x g a b t).x j⟫_ℝ ≤ t^2*ζ₀ y (Λ D y) := by
  obtain ⟨_,_,hj,_,hz,_⟩ := sizes h ho
  obtain ⟨_,_,_,hu,_,hv,_⟩ := rampBounds h ho hb hi
  have hp := Arc.startPos h.1.1.1
  have hn : ∀ v : Plane, (∀ m, 0 ≤ v m) → ⟪v,(1-D.b j) • Arc.start (Y D y)⟫_ℝ ≤ 0 := by
    intro v h
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (innerPos h (fun m => (hp m).le))
  dsimp only [block]
  erw [dot,dot,extend,if_pos rfl,ha.1,hb.1]
  constructor
  · linarith only [hn (x i-g i) (hx.2.1 _ hi).1,mul_le_mul_of_nonneg_right hu
      (show 0 ≤ t^2*ζ₀ y (Λ D y) by positivity)]
  linarith only [hn _ (Arc.nonneg (hx.1.2.1 _ hi).2.1),mul_le_mul_of_nonneg_right hv
    (show 0 ≤ t^2*ζ₀ y (Λ D y) by positivity)]

lemma compatible
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (c : Block) (hc : c.ok D j l) (hs : c.small D y j l) :
    fits k j l (block D y j x g a b t) c := by
  intro i hi u hu
  obtain ⟨hz,hg⟩ := endDot h ho hx ha hb ht hi
  obtain ⟨⟨hu₀,hu₁⟩,hv₀,hv₁⟩ := hs u hu
  obtain ⟨_,hq,hd,_⟩ := hc.2.2.2.2 u hu
  have hw := zero_lt_one.trans h.1.1.1
  have hp := (sizes h ho).2.2.2.2.1
  obtain ⟨hr,hr'⟩ := charges h ho hx ha hb t hi
  have he := mul_le_mul_of_nonneg_left (enough h ho) (sq_nonneg t)
  constructor
  · apply (mul_le_mul hz hv₁ hv₀ (by positivity)).trans
    apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) hd)
    rw [show 36*t^2*Y D y*ζ₀ y (Λ D y)*(Λ D y^6*‖c.x j‖^2/Y D y) =
      ‖c.x j‖^2*(t^2*(36*ζ₀ y (Λ D y)*Λ D y^6)) by field_simp]
    exact mul_le_mul_of_nonneg_left (he.trans ((le_add_of_nonneg_left
      (norm_nonneg _)).trans hr)) (sq_nonneg _)
  apply (mul_le_mul hg hu₁ hu₀ (by positivity)).trans
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) hq)
  rw [show t^2*ζ₀ y (Λ D y)*(Λ D y^6*‖c.x j‖^2) =
    ‖c.x j‖^2*(t^2*(ζ₀ y (Λ D y)*Λ D y^6)) by ring]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact le_trans (by linarith only [show 0 ≤ t^2*(ζ₀ y (Λ D y)*Λ D y^6) by positivity])
    (he.trans hr')

end Four

end
end Manuscript
