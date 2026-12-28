-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.LocalFlow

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

lemma extendFlow (hf : LipschitzWith 1 f) (hu : solves f u a b) (ht : t ∈ Set.Ioo a b)
    (hz : 0 ∈ Set.Ioo a b) (h : ∀ w ∈ Set.Ioo c d,
      w ∈ Set.Ioo a b ∨ w ∈ Set.Ioo (t-1/2) (t+1/2)) :
    ∃ v, v 0 = u 0 ∧ solves f v c d := by
  obtain ⟨v,hv,hv'⟩ := unitTime hf (u t) t
  let w := fun y => if y ∈ Set.Ioo a b then u y else v y
  refine ⟨w,if_pos hz,?_⟩
  intro z h₁
  have move (q : ℝ → Plane) (hq : HasDerivAt q (f (q z)) z) (he : w =ᶠ[𝓝 z] q) :
      HasDerivAt w (f (w z)) z := by
    rw [he.eq_of_nhds]
    exact hq.congr_of_eventuallyEq he
  rcases h z h₁ with h|h
  · apply move u (hu z h)
    filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
    exact if_pos hy
  apply move v (hv' z h)
  filter_upwards [Ioo_mem_nhds h.1 h.2] with y hy
  unfold w
  split
  · rename_i hy'
    exact sameFlow hf hu hv' ht ⟨by linarith,by linarith⟩ hv.symm hy' hy
  exact rfl

lemma finiteFlow (hf : LipschitzWith 1 f) (x : Plane) (n : ℕ) :
    ∃ u, u 0 = x ∧ solves f u (-(n:ℝ)/4-1/2) (n/4+1/2) := by
  induction n with
  | zero => simpa using unitTime hf x 0
  | succ n ih =>
    obtain ⟨u,h₀,hu⟩ := ih
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
    rw [Nat.cast_succ]
    obtain ⟨v,hv,hv'⟩ := extendFlow hf hu (t:=(n+1)/4) (c:=-(n:ℝ)/4-1/2)
      (d:=(n+1)/4+1/2) (by constructor <;> linarith) (by constructor <;> linarith)
      (by simp only [Set.mem_Ioo];intro w h;by_cases hh : w < n/4+1/2 <;> grind)
    obtain ⟨w,hw,hw'⟩ := extendFlow hf hv' (t:=-(n+1)/4) (c:=-(n+1)/4-1/2)
      (d:=(n+1)/4+1/2) (by constructor <;> linarith) (by constructor <;> linarith)
      (by simp only [Set.mem_Ioo];intro w h;by_cases hh : -(n:ℝ)/4-1/2 < w <;> grind)
    exact ⟨_,hw.trans (hv.trans h₀),hw'⟩

lemma fullFlow (hf : LipschitzWith 1 f) (x : Plane) :
    ∃ u : ℝ → Plane, u 0 = x ∧ ∀ t, HasDerivAt u (f (u t)) t := by
  have all (t : ℝ) : ∃ a b u, u 0 = x ∧ solves f u a b ∧
      0 ∈ Set.Ioo a b ∧ t ∈ Set.Ioo a b := by
    obtain ⟨n,hn⟩ := exists_nat_gt (4*|t|)
    obtain ⟨u,hu,h⟩ := finiteFlow hf x n
    exact ⟨_,_,_,hu,h,by constructor <;> linarith [abs_nonneg t],by
      constructor <;> linarith [le_abs_self t,neg_le_abs t]⟩
  choose a b u hu h h₀ ht using all
  refine ⟨fun t => u t t,hu 0,?_⟩
  intro t
  apply (h t t (ht t)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (ht t).1 (ht t).2] with z hz
  exact sameFlow hf (h z) (h t) (h₀ z) (h₀ t) ((hu z).trans (hu t).symm) (ht z) hz

end Arc

end
end Manuscript
