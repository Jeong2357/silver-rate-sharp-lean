-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.Motion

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

lemma motionAt (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0))
    (t : ℝ) :
    ∃ a b, motion u W t a b ∧ ((0 ≤ a ∧ b ≤ 0) ∨
      (a = velocity W κ (u t) 0 ∧ b = velocity W κ (u t) 1)) := by
  have hp := staysPositive hw hk hu h₀
  by_cases hh : foot W (u t) = tip W
  · refine ⟨0,0,⟨?_,?_⟩,Or.inl ⟨le_rfl,le_rfl⟩⟩
    · apply (hasDerivAt_const t (tip W 0)).hasDerivWithinAt.congr_of_eventuallyEq
      · filter_upwards [self_mem_nhdsWithin] with z hz
        rw [staysTip hw hk hu hh hz]
      rw [hh]
    apply (hasDerivAt_const t (tip W 1)).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [staysTip hw hk hu hh hz]
    rw [hh]
  rcases lt_or_ge (lengthSq W (u t)) ((1+alpha W)^2) with h|h
  · have hc : ContinuousAt (fun z => lengthSq W (u z)) t :=
      (show Continuous (lengthSq W) by unfold lengthSq;fun_prop).continuousAt.comp (hu t).continuousAt
    have he : ∀ᶠ z in 𝓝 t, foot W (u z) = u z := by
      filter_upwards [hc.eventually (gt_mem_nhds h)] with z hz
      exact insideFoot hw (hp z) (le_of_lt hz)
    refine ⟨_,_,⟨?_,?_⟩,Or.inr ⟨rfl,rfl⟩⟩
    · exact ((coordDiff hu 0 t).congr_of_eventuallyEq
        (he.mono fun z hz => by rw [hz])).hasDerivWithinAt
    exact ((coordDiff hu 1 t).congr_of_eventuallyEq
      (he.mono fun z hz => by rw [hz])).hasDerivWithinAt
  rcases le_or_gt (alpha W) (u t 0) with h₁|h₁
  · obtain ⟨a,b,hh,hp'⟩ := followArc hw hk hu h₀ ⟨h₁,h,hh⟩
    exact ⟨a,b,hh,Or.inl hp'⟩
  have he : ∀ᶠ z in 𝓝[Set.Ici t] t, foot W (u z) = WithLp.toLp 2 ![u z 0,1] := by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      ((coordDiff hu 0 t).continuousAt.eventually (gt_mem_nhds h₁))] with z hz hz'
    exact topFoot hw (hp z) (le_of_lt hz') (h.trans ((sqIncreasing hw hk hu h₀).monotone hz))
  have he' := topFoot hw (hp t) h₁.le h
  refine ⟨_,0,⟨?_,?_⟩,Or.inl ⟨(velBounds hw hk (hp t) 0).1.le,le_rfl⟩⟩
  · apply (coordDiff hu 0 t).hasDerivWithinAt.congr_of_eventuallyEq
    · filter_upwards [he] with z hz
      rw [hz];rfl
    rw [he'];rfl
  apply (hasDerivAt_const t (1:ℝ)).hasDerivWithinAt.congr_of_eventuallyEq
  · filter_upwards [he] with z hz
    rw [hz];rfl
  rw [he'];rfl

end Arc

end
end Manuscript
