-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Copy

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Glue
variable {D : Data} {k j l m i u : ℕ} {a b c : Block}

variable {d : ℕ} {T : Space a.dim →ₗᵢ[ℝ] Space d} {V : Space b.dim →ₗᵢ[ℝ] Space d} {t : ℝ}

variable {p q : Patch d}

def combined (p q : Patch d) (j : ℕ) : Block where
  dim := d
  x i := if i < j then p.x i else q.x i
  z i := if i < j then p.z i else q.z i
  g i := if i < j then p.g i else q.g i
  q i := if i < j then p.q i else q.q i

def cross (p q : Patch d) (k j l : ℕ) :=
  ∀ i ∈ Ico k j, ∀ u ∈ Ico j l,
    ⟪p.z i,q.g u⟫_ℝ ≤ p.q i+q.bl.dual u ∧ ⟪p.g i,q.z u⟫_ℝ ≤ p.bl.dual i+q.q u

lemma xLeft (he : p.x j = q.x j) (hi : i ≤ j) :
    (combined p q j).x i = p.x i := by
  change (if i < j then p.x i else q.x i) = _
  rcases hi.lt_or_eq with h|h
  · rw [if_pos h]
  rw [h,if_neg (lt_irrefl _),he]

lemma xRight (p q : Patch d) (hi : j ≤ i) : (combined p q j).x i = q.x i :=
  if_neg hi.not_gt

lemma dualLeft (p q : Patch d) (hi : i < j) : (combined p q j).dual i = p.bl.dual i := by
  change ⟪if i < j then p.g i else q.g i,if i < j then p.z i else q.z i⟫_ℝ -
    (if i < j then p.q i else q.q i) = _
  rw [if_pos hi,if_pos hi,if_pos hi]
  rfl

lemma dualRight (p q : Patch d) (hi : j ≤ i) : (combined p q j).dual i = q.bl.dual i := by
  change ⟪if i < j then p.g i else q.g i,if i < j then p.z i else q.z i⟫_ℝ -
    (if i < j then p.q i else q.q i) = _
  rw [if_neg hi.not_gt,if_neg hi.not_gt,if_neg hi.not_gt]
  rfl

lemma spliceOK (hp : p.bl.ok D k j) (hq : q.bl.ok D j l) (he : p.x j = q.x j)
    (hc : cross p q k j l) : (combined p q j).ok D k l := by
  refine ⟨hp.1.trans hq.1,hq.2.1,?_,?_,?_⟩
  · rw [xLeft he hp.1.le]
    exact hp.2.2.1
  · rw [xRight p q hq.1.le]
    exact hq.2.2.2.1
  intro i hi
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  rcases lt_or_ge i j with hij|hij
  · have hi' := mem_Ico.mpr ⟨hi₁,hij⟩
    obtain ⟨hx,hq',hd,hh,hu⟩ := hp.2.2.2.2 i hi'
    rw [dualLeft p q hij,xLeft he hij.le,xLeft he hij]
    simp only [combined,if_pos hij]
    refine ⟨hx,hq',hd,hh,?_⟩
    intro u hu'
    obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hu'
    split
    next h => exact hu u (mem_Ico.mpr ⟨hu₁,h⟩)
    next h => exact (hc i hi' u (mem_Ico.mpr ⟨not_lt.mp h,hu₂⟩)).2
  have hi' := mem_Ico.mpr ⟨hij,hi₂⟩
  obtain ⟨hx,hq',hd,hh,hu⟩ := hq.2.2.2.2 i hi'
  rw [dualRight p q hij,xRight p q hij,xRight p q (hij.trans (Nat.le_succ _))]
  simp only [combined,if_neg hij.not_gt]
  refine ⟨hx,hq',hd,hh,?_⟩
  intro u hu'
  obtain ⟨hu₁,hu₂⟩ := mem_Ico.mp hu'
  split
  next h =>
    have ht := (hc u (mem_Ico.mpr ⟨hu₁,h⟩) i hi').1
    rw [real_inner_comm,add_comm (p.q u)] at ht
    exact ht
  next h => exact hu u (mem_Ico.mpr ⟨not_lt.mp h,hu₂⟩)

end Glue

end
end Manuscript
