-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.ArcSet

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

lemma nonneg (hg : g ∈ K W) (i : Fin 2) : 0 ≤ g i := by
  fin_cases i
  · exact hg.1
  exact hg.2.1

lemma normK (hw : 1 < W) (hg : g ∈ K W) : ‖g‖ ≤ 1+2*alpha W := by
  have ha := alphaPos hw
  let m := max (g 0-alpha W) 0
  have hm : 0 ≤ m := le_max_right _ _
  have hc : m^2+(g 1+alpha W)^2 ≤ (1+alpha W)^2 := hg.2.2
  have hc' : m ≤ 1+alpha W := by nlinarith [sq_nonneg (g 1+alpha W)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [normSq]
  have hu : g 0 ≤ m+alpha W := by linarith [show g 0-alpha W ≤ m from le_max_left _ _]
  nlinarith [pow_le_pow_left₀ hg.1 hu 2,hg.2.1]

theorem projection : projected := by
  intro W hw x g h
  have hs := (supportIff h.1).mp h
  constructor
  · intro z hz
    have he := hs z hz
    rw [real_inner_comm,inner_sub_left] at he
    exact sub_nonpos.mp he
  intro hx
  refine ⟨fun i => ⟨nonneg h.1 i,?_⟩,normK hw h.1⟩
  by_contra! ht
  let w := Function.update (fun l => g l) i (x i)
  let z : Plane := WithLp.toLp 2 w
  have hz : z ∈ K W := by
    apply down hw h.1
    intro l
    change 0 ≤ w l ∧ w l ≤ g l
    by_cases he : l = i
    · subst l; simp [w,hx,ht.le]
    simp [w,he,nonneg h.1]
  have hu := hs z hz
  rw [dot] at hu
  fin_cases i <;> simp [z,w,PiLp.sub_apply] at hu ht <;> nlinarith

lemma rightmost (hw : 1 < W) (hg : g ∈ K W) : g 0 ≤ alpha W+sqrt (1+2*alpha W) := by
  have ha := alphaPos hw
  have hh := sq_sqrt (by positivity : 0 ≤ 1+2*alpha W)
  have ht := sqrt_nonneg (1+2*alpha W)
  have hc : max (g 0-alpha W) 0 ≤ sqrt (1+2*alpha W) := by
    nlinarith [hg.2.2,hg.2.1,le_max_right (g 0-alpha W) 0]
  linarith [le_max_left (g 0-alpha W) 0]

lemma tipMem (hw : 1 < W) : tip W ∈ K W := by
  have ha := alphaPos hw
  change 0 ≤ alpha W+sqrt (1+2*alpha W) ∧ (0:ℝ) ≤ 0 ∧
    max (alpha W+sqrt (1+2*alpha W)-alpha W) 0 ^ 2+(0+alpha W)^2 ≤ (1+alpha W)^2
  refine ⟨by positivity,le_rfl,?_⟩
  rw [add_sub_cancel_left,max_eq_left (sqrt_nonneg _),sq_sqrt (by positivity)]
  linarith

end Arc

end
end Manuscript
