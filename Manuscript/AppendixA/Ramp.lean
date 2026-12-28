-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Tail

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Ramp
variable {W H x t : ℝ}

def a (W H x : ℝ) := min (x/(2*W+1)) (H/(2*W))
def g (W H x : ℝ) := min 1 (x-2*W*a W H x)
def z (W H x : ℝ) := x-g W H x
def u (W H x : ℝ) := z W H x-2*W*a W H x
def q (W H x : ℝ) := W*(a W H x)^2+u W H x

lemma base (hw : 0 < W) (hh : 0 < H) (hb : H ≤ W) (hx : 0 ≤ x) :
    0 ≤ a W H x ∧ 2*W*a W H x ≤ H ∧ a W H x ≤ g W H x ∧ g W H x ≤ 1 ∧
    (g W H x = a W H x ∨ 2*W*a W H x = H) ∧
    0 ≤ u W H x ∧ (u W H x = 0 ∨ g W H x = 1) := by
  have ha : 0 ≤ a W H x := by unfold a; positivity
  have hc : 2*W*a W H x ≤ H := by
    rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hd : a W H x ≤ 1 := by nlinarith
  have he : a W H x*(2*W+1) ≤ x :=
    (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  refine ⟨ha,hc,le_min hd (by linarith),min_le_left _ _,?_,?_,?_⟩
  · rcases min_choice (x/(2*W+1)) (H/(2*W)) with h|h
    · left
      have ht := (eq_div_iff (by positivity : 2*W+1 ≠ 0)).mp (show a W H x = _ from h)
      unfold g
      rw [show x-2*W*a W H x = a W H x by linarith, min_eq_right hd]
    right
    rw [mul_comm]
    exact (eq_div_iff (by positivity)).mp h
  · unfold u z
    linarith [show g W H x ≤ x-2*W*a W H x from min_le_right _ _]
  · rcases min_choice 1 (x-2*W*a W H x) with h|h
    · exact Or.inr h
    left
    unfold u z g
    rw [h]; ring

lemma dual (hw : 0 < W) (hh : 0 < H) (hb : H ≤ W) (hx : 0 ≤ x) :
    g W H x*z W H x-q W H x =
      W*(a W H x)^2+(g W H x-a W H x)*(2*W*a W H x) := by
  obtain ⟨_,_,_,_,_,_,hu⟩ := base hw hh hb hx
  have hh' : g W H x*u W H x = u W H x := by rcases hu with h|h <;> simp [h]
  unfold q
  unfold u at hh' ⊢
  linarith

lemma small (hw : 0 < W) (hp : 0 < H) (hx : x ≤ H) (hh : H ≤ W) :
    a W H x = x/(2*W+1) ∧ g W H x = x/(2*W+1) := by
  have hc : x/(2*W+1) ≤ H/(2*W) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have ha : a W H x = x/(2*W+1) := min_eq_left hc
  refine ⟨ha,?_⟩
  unfold g
  rw [ha,show x-2*W*(x/(2*W+1)) = x/(2*W+1) by field_simp;ring]
  exact min_eq_right ((div_le_one (by positivity)).mpr (by linarith))

lemma large (hw : 0 < W) (hh : 0 < H) (hb : H ≤ W) (hx : H+1 ≤ x) : g W H x = 1 :=
  min_eq_left (by linarith [(base hw hh hb (by linarith : 0 ≤ x)).2.1])
end Ramp

end
end Manuscript
