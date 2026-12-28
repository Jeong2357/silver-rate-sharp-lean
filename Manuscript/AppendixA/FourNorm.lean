-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourStep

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

lemma scaled (h : zone D y) (ho : ordinaryInput D y k j)
    (ha : valid a D y k j ζ s) (ht : 0 < t) (ht' : t ≤ eps D y) (hi : i ∈ Ico k j) :
    0 ≤ t*a.x i ∧ t*a.x i ≤ 36*(P D y/Λ D y) ∧ 0 ≤ t*a.z i ∧ t*a.z i ≤ 36*(P D y/Λ D y) ∧
    0 ≤ t*a.g i ∧ t*a.g i ≤ 1 := by
  obtain ⟨hu,hv,hz,hz',hg,hg',_⟩ := rampBounds h ho ha hi
  obtain ⟨_,hw,_,_,_,he,_,he'⟩ := scale h
  have hw' := zero_lt_one.trans hw
  have hj := (sizes h ho).2.2.1
  have hh : t*(36*Y D y) ≤ 36*(P D y/Λ D y) := by
    rw [← he',mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht' hw'.le) (by norm_num)
  exact ⟨mul_nonneg ht.le (by linarith),(mul_le_mul_of_nonneg_left hv ht.le).trans hh,
    mul_nonneg ht.le hz,(mul_le_mul_of_nonneg_left hz' ht.le).trans hh,mul_nonneg ht.le hg,
    mul_le_one₀ (ht'.trans he) hg hg'⟩

lemma firstSize
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (ht' : t ≤ eps D y) :
    ‖x k‖ ≤ ‖(block D y j x g a b t).x k‖ ∧ eps D y*(D.b j/324) ≤ ‖(block D y j x g a b t).x k‖ ∧
    ‖(block D y j x g a b t).x k‖ ≤ ‖x k‖+72*(P D y/Λ D y) := by
  have hk := mem_Ico.mpr ⟨le_rfl,ho.1⟩
  have he := (scale h).2.2.2.2.1
  obtain ⟨hu,hv,_⟩ := scaled h ho ha he le_rfl hk
  obtain ⟨hu',hv',_⟩ := scaled h ho hb ht ht' hk
  dsimp only [block]
  rw [extend,if_neg ho.1.ne]
  obtain ⟨hp,hq,hr⟩ := vectorSize (x k) (eps D y*a.x k) (t*b.x k)
  rw [abs_of_nonneg hu] at hq hr
  rw [abs_of_nonneg hu'] at hr
  exact ⟨hp,(mul_le_mul_of_nonneg_left (rampBounds h ho ha hk).1 he.le).trans hq,
    hr.trans (by linarith)⟩

lemma lastSize (h : zone D y) (ho : ordinaryInput D y k j) (x g : ℕ → Plane) (a b : Line) (t : ℝ) :
    D.b j-1 ≤ ‖(block D y j x g a b t).x j‖ := by
  dsimp only [block];rw [extend,if_pos rfl]
  apply le_trans _ (vectorSize _ _ _).1
  have hj := (sizes h ho).2.2.1
  have hh : 1 ≤ ‖Arc.start (Y D y)‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Arc.normSq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_neg (by linarith)]
  nlinarith

lemma extremes
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (ht' : t ≤ eps D y) :
    0 < ‖(block D y j x g a b t).x k‖ ∧ 0 < ‖(block D y j x g a b t).x j‖ := by
  have hj := (sizes h ho).2.2.1
  have he := (scale h).2.2.2.2.1
  exact ⟨lt_of_lt_of_le (by have := zero_lt_one.trans hj; positivity)
    (firstSize h ho hx ha hb ht ht').2.1,(sub_pos.mpr hj).trans_le (lastSize h ho x g a b t)⟩

lemma ok
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (ht' : t ≤ eps D y) : (block D y j x g a b t).ok D k j := by
  obtain ⟨hu,hv⟩ := extremes h ho hx ha hb ht ht'
  refine ⟨ho.1,ho.2.1,norm_pos_iff.mp hu,norm_pos_iff.mp hv,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := plus h ho hx ha hb t hi
  obtain ⟨h₃,h₄⟩ := charges h ho hx ha hb t hi
  have hw := zero_lt_one.trans h.1.1.1
  exact ⟨h₁,le_trans (by positivity) h₃,le_trans (by positivity) h₄,h₂,
    fun _ hl => support h ho hx ha hb t hi hl⟩

end Four

end
end Manuscript
