-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FlowRange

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

lemma translate (hu : path W κ u) (a : ℝ) : path W κ (fun t => u (t+a)) := by
  intro t
  simpa [Function.comp_def] using (hu (t+a)).scomp t ((hasDerivAt_id' t).add_const a)

lemma graphCont (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0))
    (ha : 0 < a) : ContinuousAt (graph u) a :=
  (coordDiff hu 1 (timeAt u a)).continuousAt.comp (timeCont hw hk hu h₀ ha)

lemma pathsEqual (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (hv : path W κ v)
    (he : u a = v b) : ∀ t, u (t+a) = v (t+b) := by
  have heq := ODE_solution_unique_univ (v:=fun _ => velocity W κ) (s:=fun _ => Set.univ)
    (fun _ => (velLip hw hk).lipschitzOnWith)
    (f:=fun t => u (t+a)) (g:=fun t => v (t+b))
    (fun t => ⟨translate hu a t,Set.mem_univ _⟩)
    (fun t => ⟨translate hv b t,Set.mem_univ _⟩) (t₀:=0) (by simp [he])
  exact congrFun heq

lemma sameGraph (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (hv : path W κ v)
    (hu₀ : positive (u 0)) (hv₀ : positive (v 0)) (ha : 0 < a) (hb : 0 < b)
    (he : graph u a = graph v a) : graph u b = graph v b := by
  have hx : u (timeAt u a) = v (timeAt v a) := by
    ext i
    fin_cases i
    · exact (timeEq hw hk hu hu₀ ha).trans (timeEq hw hk hv hv₀ ha).symm
    exact he
  have hh := pathsEqual hw hk hu hv hx (timeAt u b-timeAt u a)
  rw [sub_add_cancel] at hh
  have ht : timeAt u b-timeAt u a+timeAt v a = timeAt v b := by
    apply (strictCoord hw hk hv hv₀ 0).injective
    dsimp only
    rw [← hh,timeEq hw hk hu hu₀ hb,timeEq hw hk hv hv₀ hb]
  rw [ht] at hh
  unfold graph
  rw [hh]

lemma orderGraph (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (hv : path W κ v)
    (hu₀ : positive (u 0)) (hv₀ : positive (v 0)) (ha : 0 < a) (hb : 0 < b)
    (he : graph u a ≤ graph v a) : graph u b ≤ graph v b := by
  by_contra! hn
  have hc : ContinuousOn (fun z => graph u z-graph v z) (Set.uIcc a b) := by
    intro z hz
    have hp : 0 < z := (lt_min ha hb).trans_le hz.1
    exact ((graphCont hw hk hu hu₀ hp).sub (graphCont hw hk hv hv₀ hp)).continuousWithinAt
  have hm : 0 ∈ Set.uIcc (graph u a-graph v a) (graph u b-graph v b) :=
    ⟨min_le_of_left_le (by linarith),le_max_of_le_right (by linarith)⟩
  obtain ⟨z,hz,h⟩ := intermediate_value_uIcc hc hm
  exact hn.not_ge (sameGraph hw hk hu hv hu₀ hv₀ ((lt_min ha hb).trans_le hz.1) hb
    (sub_eq_zero.mp h)).le

end Arc

end
end Manuscript
