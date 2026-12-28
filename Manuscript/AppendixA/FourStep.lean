-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourTurn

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

lemma planarStep (h : zone D y) (hx : planar D y k j x g) (hi : i ∈ Ico k j) :
    extend D y j x (i+1) = (1-D.b (i+1)) • g i + (1-D.b (i+1)/D.κ) • (x i-g i) := by
  obtain ⟨hki,hij⟩ := mem_Ico.mp hi
  unfold extend
  split_ifs with he
  · have hu : x i = Arc.start (Y D y) := by rw [show i=j-1 by omega];exact hx.1.1
    have hg : g i = Arc.start (Y D y) := by
      rw [← Arc.footEq h.1.1.1 (hx.1.2.1 _ hi).2,hu]
      apply Arc.insideFoot h.1.1.1 (Arc.startPos h.1.1.1)
      change (max (1/Y D y-alpha (Y D y)) 0)^2+(1+alpha (Y D y))^2 ≤ _
      rw [max_eq_right (sub_nonpos.mpr (Arc.switchBounds h.1.1).2.2.2.2)]
      simp
    rw [he,hu,hg,sub_self,smul_zero,add_zero]
  rw [hx.1.2.2 (i+1) (mem_Ioo.mpr (by omega)),Nat.add_sub_cancel,planeGrad]
  simp only [div_eq_mul_inv];module

lemma addVec (u v : Plane) (a b c d : ℝ) :
    vector (u+v) (a+c) (b+d) = vector u a b + vector v c d := by
  ext m;fin_cases m <;> rfl
lemma smulVec (u : Plane) (a b t : ℝ) :
    vector (t • u) (t*a) (t*b) = t • vector u a b := by
  ext m;fin_cases m <;> rfl

lemma plus
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (t : ℝ) (hi : i ∈ Ico k j) :
    (block D y j x g a b t).x i = (block D y j x g a b t).z i+(block D y j x g a b t).g i ∧
    (block D y j x g a b t).x (i+1) = (1-D.b (i+1)) • (block D y j x g a b t).g i + (1-D.b (i+1)/D.κ) • (block D y j x g a b t).z i := by
  obtain ⟨h₁,h₂,_⟩ := ha.2.2 _ hi
  obtain ⟨h₃,h₄,_⟩ := hb.2.2 _ hi
  dsimp only [block]
  constructor
  · erw [extend,if_neg (mem_Ico.mp hi).2.ne,← addVec,sub_add_cancel,h₁,h₃,mul_add,mul_add]
  erw [planarStep h hx hi,h₂,h₄,← smulVec,← smulVec,← addVec]
  congr 1 <;> ring

lemma support
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (t : ℝ) (hi : i ∈ Ico k j) (hl : l ∈ Ico k j) :
    ⟪(block D y j x g a b t).g i,(block D y j x g a b t).z l⟫_ℝ ≤ (block D y j x g a b t).dual i + (block D y j x g a b t).q l := by
  dsimp only [Block.dual,block]
  erw [dot,dot]
  linarith only [(Arc.projection _ h.1.1.1 _ _ (hx.1.2.1 _ hl).2).1 _ (hx.1.2.1 _ hi).2.1,
    mul_le_mul_of_nonneg_left ((ha.2.2 _ hi).2.2.1 _ hl) (sq_nonneg (eps D y)),
    mul_le_mul_of_nonneg_left ((hb.2.2 _ hi).2.2.1 _ hl) (sq_nonneg t)]

lemma charges
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (t : ℝ) (hi : i ∈ Ico k j) :
    ‖x i-g i‖ + t^2*((D.b j)^2/(3000*Y D y)) ≤ (block D y j x g a b t).q i ∧
    t^2*((D.b j)^2/(3000*Y D y)) ≤ (block D y j x g a b t).dual i := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp (rampBounds h ho ha hi).2.2.2.2.2.2
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp (rampBounds h ho hb hi).2.2.2.2.2.2
  have hw := zero_lt_one.trans h.1.1.1
  have hp : 0 ≤ (D.b j)^2/(3000*Y D y) := by positivity
  dsimp only [Block.dual,block]
  rw [dot]
  constructor
  · exact add_le_add (le_add_of_le_of_nonneg (hx.2.1 _ hi).2.1
      (mul_nonneg (sq_nonneg _) (hp.trans h₁))) (mul_le_mul_of_nonneg_left h₃ (sq_nonneg _))
  linarith only [mul_nonneg (sq_nonneg (eps D y)) (hp.trans h₂),
    mul_le_mul_of_nonneg_left h₄ (sq_nonneg t)]

end Four

end
end Manuscript
