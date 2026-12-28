-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.SlopeMotion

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

lemma tangent (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0)) (a b : ℝ) :
    u b 1 ≤ u a 1+inclination W κ u a*(u b 0-u a 0) := by
  let m := inclination W κ u a
  let f := fun z => u z 1-m*u z 0
  have hd (z : ℝ) : HasDerivAt f (velocity W κ (u z) 1-m*velocity W κ (u z) 0) z :=
    (coordDiff hu 1 z).sub ((coordDiff hu 0 z).const_mul m)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (hd z).continuousAt
  have hp (z : ℝ) := (velBounds hw hk (staysPositive hw hk hu h₀ z) 0).1
  have ha := slopeAnti hw hk hu h₀
  suffices f b ≤ f a by unfold f m at this;linarith
  rcases le_total a b with h|h
  · have h' : AntitoneOn f (Set.Icc a b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc ..) hc.continuousOn
        (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
      intro z hz
      rw [(hd z).deriv]
      exact sub_nonpos.mpr ((div_le_iff₀ (hp z)).mp (ha (interior_subset hz).1))
    exact h' (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  have h' : MonotoneOn f (Set.Icc b a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..) hc.continuousOn
      (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    intro z hz
    rw [(hd z).deriv]
    exact sub_nonneg.mpr ((le_div_iff₀ (hp z)).mp (ha (interior_subset hz).2))
  exact h' (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

end Arc

end
end Manuscript
