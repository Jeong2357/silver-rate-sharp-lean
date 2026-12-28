-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.ArcMaximum

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

variable {D : Data} {y B M : ℝ} {k i j u : ℕ}

lemma construct (hw : 1 < Y D y) (hk : 0 < D.κ) (hkj : k < j)
    (h : ∀ i ∈ Ioo k j, D.b i < D.κ) : ∃ x g, planeRun D y k j x g := by
  have hl : k ≤ j-1 := by omega
  induction hl using Nat.decreasingInduction with
  | self =>
    exact ⟨fun _ => start (Y D y),fun _ => foot (Y D y) (start (Y D y)),rfl,
      fun _ _ => ⟨startPos hw,footProj hw _⟩,fun i hi => by have := mem_Ioo.mp hi;omega⟩
  | of_succ a ha ih =>
    obtain ⟨x,g,h₀,hp,hs⟩ := ih (by omega) (fun i hi => h i (by
      have := mem_Ioo.mp hi;exact mem_Ioo.mpr ⟨by omega,by omega⟩))
    obtain ⟨z,hz,he⟩ := backwards hw hk (h (a+1) (mem_Ioo.mpr (by omega)))
      (hp _ (mem_Ico.mpr ⟨le_rfl,by omega⟩)).1
    refine ⟨fun i => if i=a then z else x i,fun i => if i=a then foot (Y D y) z else g i,
      by simp [show j-1≠a by omega,h₀],?_,?_⟩
    · intro i hi
      obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
      dsimp only
      split
      · exact ⟨hz,footProj hw z⟩
      exact hp i (mem_Ico.mpr ⟨by omega,hi₂⟩)
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Ioo.mp hi
    by_cases hi' : i = a+1
    · subst i
      simp only [Nat.succ_ne_self,if_false,Nat.add_sub_cancel,if_true]
      exact he
    simp only [if_neg (by omega : i ≠ a),if_neg (by omega : i-1 ≠ a)]
    exact hs _ (mem_Ioo.mpr ⟨by omega,hi₂⟩)

lemma quadrant (hw : 1 < W) (hx : ∀ i, 0 ≤ x i) (hn : ‖x‖ ≤ 1) : x ∈ K W := by
  have ha := alphaPos hw
  have hs : x 0^2+x 1^2 ≤ 1 := by rw [← normSq];nlinarith [norm_nonneg x]
  have hh : max (x 0-alpha W) 0 ≤ x 0 := max_le (by linarith) (hx 0)
  have hh' : x 1 ≤ 1 := by nlinarith [sq_nonneg (x 0)]
  exact ⟨hx _,hx _,by nlinarith [pow_le_pow_left₀ (le_max_right _ _) hh 2]⟩

lemma supportNorm (hw : 1 < W) (hx : positive x) (h : proj W x g) :
    (∀ i, 0 ≤ x i-g i) ∧ ‖x-g‖ ≤ ⟪g,x-g⟫_ℝ := by
  have hh (i : Fin 2) := sub_nonneg.mpr (coordLe hw (hx i).le h)
  refine ⟨hh,?_⟩
  by_cases he : x-g = 0
  · simp [he]
  have hp := norm_pos_iff.mpr he
  have hm : ‖x-g‖⁻¹ • (x-g) ∈ K W := by
    apply quadrant hw
    · exact fun i => mul_nonneg (inv_pos.mpr hp).le (hh i)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have ht := (projection W hw x g h).1 _ hm
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hp.ne'] at ht
  exact ht

end Arc

end
end Manuscript
