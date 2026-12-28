-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.GraphConcave

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

open Filter Topology MeasureTheory
variable {κ a b c d t : ℝ} {u v : ℝ → Plane} {i : Fin 2}

lemma underStep {z : Plane} (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0))
    (hx : positive x) (hz : positive z) (he : z = x-a • velocity W κ x)
    (hh : z 1 ≤ graph u (z 0)) : x 1 ≤ graph u (x 0) := by
  obtain ⟨v,hv,hv'⟩ := fullFlow (velLip hw hk) x
  have hp : positive (v 0) := hv.symm ▸ hx
  have h := tangent hw hk hv' hp 0 (timeAt v (z 0))
  rw [timeEq hw hk hv' hp (hz 0),inclination,hv] at h
  have h₁ : z 1 = x 1-a*velocity W κ x 1 := by rw [he];rfl
  have h₂ : z 0 = x 0-a*velocity W κ x 0 := by rw [he];rfl
  have hm : graph v (z 0) ≤ z 1 := by
    apply h.trans_eq
    rw [h₁,h₂,sub_right_comm,sub_self,zero_sub]
    have := (velBounds hw hk hx 0).1
    field_simp
    <;> ring
  have ht := orderGraph hw hk hv' hu hp h₀ (hz 0) (hx 0) (hm.trans hh)
  have hn : timeAt v (x 0) = 0 := by rw [← hv,atTime hw hk hv' hp]
  rw [graph,hn,hv] at ht
  exact ht

lemma underCurve {D : Data} {y : ℝ} {k j : ℕ} {x g : ℕ → Plane}
    (hw : 1 < Y D y) (hk : 1 ≤ D.κ) (hu : path (Y D y) D.κ u) (h₀ : u 0 = x (j-1))
    (hr : planeRun D y k j x g) (i : ℕ) (hi : i ∈ Ico k j) :
    x i 1 ≤ graph u (x i 0) := by
  obtain ⟨hki,hij⟩ := mem_Ico.mp hi
  have hp : positive (u 0) := by
    rw [h₀]
    exact (hr.2.1 _ (mem_Ico.mpr (by omega))).1
  suffices ∀ l ≤ j-1, k ≤ l → x l 1 ≤ graph u (x l 0) from this _ (by omega) hki
  intro l hl
  induction hl using Nat.decreasingInduction with
  | self =>
    intro _
    rw [← h₀,graph,atTime hw hk hu hp]
  | of_succ l hl ih =>
    intro hkl
    have h := hr.2.2 (l+1) (mem_Ioo.mpr (by omega))
    obtain ⟨hx,hg⟩ := hr.2.1 l (mem_Ico.mpr (by omega))
    rw [Nat.add_sub_cancel,← footEq hw hg] at h
    exact underStep hw hk hu hp hx (hr.2.1 _ (mem_Ico.mpr (by omega))).1 h (ih (by omega))

lemma normBelow {z : Plane} (hw : 1 < W) (hx : positive x) (hz : positive z)
    (he : x 0 = z 0) (hh : x 1 ≤ z 1) (hn : foot W x ≠ tip W) :
    foot W z ≠ tip W ∧ ‖x‖ ≤ ‖z‖ := by
  constructor
  · intro ht
    have h := footProj hw z
    rw [ht] at h
    exact hn (footEq hw (downTip h he hh))
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [normSq,normSq,he]
  exact add_le_add le_rfl (pow_le_pow_left₀ (hx 1).le hh _)

end Arc

end
end Manuscript
