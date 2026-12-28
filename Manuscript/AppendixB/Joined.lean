-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Two

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Join
variable {D : Data} {k j i : ℕ} {y ζ s t : ℝ}
variable {a b : Line}

lemma lineNe (hj : 0 < D.b j) (hkj : k < j) {u : ℝ} (ha : valid a D y k j u s) : a.x k ≠ 0 :=
  abs_pos.mp (lt_of_lt_of_le (by unfold depth; positivity)
    (ha.2.2 _ (mem_Ico.mpr ⟨le_rfl,hkj⟩)).2.2.2.1)

lemma orthog (hj : 0 < D.b j) (hkj : k < j)
    (ha : valid a D y k j (-ζ) s) (hb : valid b D y k j ζ s) :
    ∃ t > 0, t^2*b.x k = a.x k ∧ (join a b t).turn k j := by
  have h₁ := lineNe hj hkj ha
  have h₂ := lineNe hj hkj hb
  have hs := ha.2.1.trans hb.2.1.symm
  have hp : 0 < a.x k/b.x k := by
    unfold sign at hs
    rcases lt_or_gt_of_ne h₁ with h|h <;> rcases lt_or_gt_of_ne h₂ with u|u
    · exact div_pos_of_neg_of_neg h u
    · simp [h,u,not_lt_of_ge h.le] at hs; linarith
    · simp [h,u,not_lt_of_ge u.le] at hs; linarith
    exact div_pos h u
  have he := (eq_div_iff h₂).mp (sq_sqrt hp.le)
  refine ⟨_,sqrt_pos.mpr hp,he,?_⟩
  dsimp only [Block.turn,join]
  erw [dot,ha.1,hb.1]
  linarith only [congrArg (· * ζ) he]

lemma ok (hj : 0 < D.b j) (hw : 0 < Y D y) (hkj : k < j) (hn : j ≤ D.n)
    (hz : 0 < ζ) (ha : valid a D y k j (-ζ) s) (hb : valid b D y k j ζ s) (t : ℝ) :
    (join a b t).ok D k j := by
  refine ⟨hkj,hn,?_,?_,?_⟩
  · intro h
    exact lineNe hj hkj ha (congrArg (fun u : Plane => u 0) h)
  · intro h
    have he : a.x j = 0 := congrArg (fun u : Plane => u 0) h
    linarith [ha.1]
  intro i hi
  have h₀ : 0 ≤ (1+t^2)*height D y k j := by unfold height; positivity
  obtain ⟨hl,hr⟩ := le_min_iff.mp (h₀.trans (charges ha hb t hi))
  refine ⟨(plus ha hb t hi).1,hl,hr,(plus ha hb t hi).2,?_⟩
  intro l hl'
  dsimp only [join,Block.dual]
  erw [dot,dot]
  linarith only [(ha.2.2 _ hi).2.2.1 l hl',
    mul_le_mul_of_nonneg_left ((hb.2.2 _ hi).2.2.1 l hl') (sq_nonneg t)]

lemma combineBound {u v c d A : ℝ} (t : ℝ) (h : |u*c| ≤ A*c^2) (h' : |v*d| ≤ A*d^2) :
    |⟪vec u (t*v),vec c (t*d)⟫_ℝ| ≤ A*‖vec c (t*d)‖^2 := by
  rw [dot,normSq,mul_mul_mul_comm t v t d,← sq]
  apply (abs_add_le _ _).trans
  rw [abs_mul (t^2),abs_of_nonneg (sq_nonneg t)]
  linarith only [h,mul_le_mul_of_nonneg_left h' (sq_nonneg t)]

lemma combinePos {u v c d : ℝ} (t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ ⟪vec u (t*v),vec c (t*d)⟫_ℝ := by
  rw [dot,mul_mul_mul_comm t v t d,← sq]
  positivity

end Join

end
end Manuscript
