-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourLower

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

lemma startBounds
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (ht' : t ≤ eps D y) :
    log ‖(block D y j x g a b t).x k‖ ≤ log (P D y/6+peak D k j)+2800/y+2800/Λ D y ∧
    ‖(block D y j x g a b t).x k‖ ≤ (1+1000000000/y+1000000000/Λ D y)*(sumPos D k j+P D y/6) := by
  obtain ⟨hy,_,hp,hl,_,_,hs,_⟩ := scale h
  have hy' := zero_lt_one.trans_le hy
  have hl' := zero_lt_one.trans_le hl
  have hu := (firstSize h ho hx ha hb ht ht').2.2
  have hv := hx.2.2
  obtain ⟨hr,hr'⟩ := Arc.peakRange D ho.1
  have hm : P D y/Λ D y ≤ P D y/1000 :=
    div_le_div_of_nonneg_left hp.le (by norm_num) (by linarith [h.2.2.1])
  constructor
  · rw [show (2800:ℝ)=7*400 by norm_num]
    apply Arc.firstLog (w:=√(Y D y)) hr hp (extremes h ho hx ha hb ht ht').1
      (by norm_num) hy' hl' (by linarith)
    rw [mul_div_assoc];linarith [show 0 < P D y/Λ D y by positivity]
  let R := 1+400/y+400/Λ D y
  have hR : 1 ≤ R := by unfold R; linarith [show 0 < 400/y by positivity,show 0 < 400/Λ D y by positivity]
  have hn : R ≤ 1+1000000000/y+1000000000/Λ D y :=
    add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) hy'.le))
      (div_le_div_of_nonneg_right (by norm_num) hl'.le)
  have hv' : ‖x k‖ ≤ R*(√(Y D y)+P D y/Λ D y+peak D k j) := hv
  have hc := mul_le_mul_of_nonneg_right hR (show 0 ≤ 72*(P D y/Λ D y) by positivity)
  apply le_trans _ (mul_le_mul hn (show √(Y D y)+P D y/Λ D y+peak D k j+72*(P D y/Λ D y)
    ≤ sumPos D k j+P D y/6 by linarith) (by positivity) (by positivity))
  linarith only [hu,hv',hc]

lemma logEnd (h : zone D y) (ho : ordinaryInput D y k j)
    (x g : ℕ → Plane) (a b : Line) (t : ℝ) :
    log (D.b j) ≤ log ‖(block D y j x g a b t).x j‖ + 1/Λ D y := by
  have hl := (scale h).2.2.2.1
  obtain ⟨_,hs,hj,_⟩ := sizes h ho
  have hh := lastSize h ho x g a b t
  have hp := (sub_pos.mpr hj).trans_le hh
  have hu := zero_lt_one.trans hj
  have hl' := zero_lt_one.trans_le hl
  have he := log_le_sub_one_of_pos (div_pos hu hp)
  rw [log_div hu.ne' hp.ne'] at he
  have hv : D.b j/‖(block D y j x g a b t).x j‖ ≤ 1+1/Λ D y := by
    rw [div_le_iff₀ hp,add_mul,one_mul,one_div,inv_mul_eq_div]
    linarith [(one_le_div hl').mpr (show Λ D y ≤ ‖(block D y j x g a b t).x j‖ by linarith)]
  linarith

end Four

end
end Manuscript
