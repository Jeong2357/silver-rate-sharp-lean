-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.ODE.ExistUnique
import Manuscript.AppendixA.ArcProduct

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

open Filter Topology
variable {f : Plane → Plane} {u v : ℝ → Plane} {a b c d t : ℝ}

def solves (f : Plane → Plane) (u : ℝ → Plane) (a b : ℝ) :=
  ∀ z ∈ Set.Ioo a b, HasDerivAt u (f (u z)) z

lemma unitTime (hf : LipschitzWith 1 f) (x : Plane) (t : ℝ) :
    ∃ u, u t = x ∧ solves f u (t-1/2) (t+1/2) := by
  let A : NNReal := ⟨‖f x‖,norm_nonneg _⟩
  let z : Set.Icc (t-1/2) (t+1/2) := ⟨t,by constructor <;> linarith⟩
  have h : IsPicardLindelof (fun _ => f) z x A 0 (2*A) 1 := by
    refine ⟨fun _ _ => hf.lipschitzOnWith,fun _ _ => continuousOn_const,?_,?_⟩
    · intro _ _ y hy
      have hl := hf.dist_le_mul y x
      have hh := Metric.mem_closedBall.mp hy
      simp only [NNReal.coe_one,one_mul] at hl
      push_cast
      change ‖f y‖ ≤ 2*‖f x‖
      change dist y x ≤ ‖f x‖ at hh
      rw [dist_eq_norm (f y) (f x)] at hl
      linarith [norm_sub_norm_le (f y) (f x)]
    dsimp [z]
    push_cast
    rw [show t+1/2-t=1/2 by ring,show t-(t-1/2)=1/2 by ring,max_self]
    linarith
  obtain ⟨u,hu,hs⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨u,hu,fun y hy => (hs y ⟨hy.1.le,hy.2.le⟩).hasDerivAt (Icc_mem_nhds hy.1 hy.2)⟩

lemma sameFlow (hf : LipschitzWith 1 f) (hu : solves f u a b) (hv : solves f v c d)
    (ht : t ∈ Set.Ioo a b) (ht' : t ∈ Set.Ioo c d) (he : u t = v t)
    {z : ℝ} (hz : z ∈ Set.Ioo a b) (hz' : z ∈ Set.Ioo c d) : u z = v z := by
  apply ODE_solution_unique_of_mem_Ioo (v:=fun _ => f) (s:=fun _ => Set.univ)
    (fun _ _ => hf.lipschitzOnWith)
    (show t ∈ Set.Ioo (max a c) (min b d) from
      ⟨max_lt ht.1 ht'.1,lt_min ht.2 ht'.2⟩) _ _ he
    (show z ∈ Set.Ioo (max a c) (min b d) from ⟨max_lt hz.1 hz'.1,lt_min hz.2 hz'.2⟩)
  · intro w hw
    exact ⟨hu w ⟨(max_lt_iff.mp hw.1).1,(lt_min_iff.mp hw.2).1⟩,Set.mem_univ _⟩
  intro w hw
  exact ⟨hv w ⟨(max_lt_iff.mp hw.1).2,(lt_min_iff.mp hw.2).2⟩,Set.mem_univ _⟩

end Arc

end
end Manuscript
