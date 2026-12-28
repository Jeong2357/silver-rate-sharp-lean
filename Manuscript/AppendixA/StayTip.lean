-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.NoCross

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

lemma continueRight (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u)
    (ht : 0 ≤ t) (he : v 0 = u 0) (hv : ∀ y ∈ Set.Icc 0 t, HasDerivAt v (velocity W κ (v y)) y) :
    u t = v t := by
  apply ODE_solution_unique_of_mem_Icc_right (v:=fun _ => velocity W κ) (s:=fun _ => Set.univ)
    (a:=0) (b:=t) (fun _ _ => (velLip hw hk).lipschitzOnWith)
    (fun z _ => (hu z).continuousAt.continuousWithinAt)
    (fun z _ => (hu z).hasDerivWithinAt)
    (fun _ _ => Set.mem_univ _) (fun z hz => (hv z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hv z ⟨hz.1,hz.2.le⟩).hasDerivWithinAt) (fun _ _ => Set.mem_univ _)
    he.symm (Set.right_mem_Icc.mpr ht)

lemma staysTip (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u)
    (ha : foot W (u a) = tip W) (hab : a ≤ b) : foot W (u b) = tip W := by
  have hf := footProj hw (u a)
  rw [ha] at hf
  have hk' := zero_lt_one.trans_le hk
  have he (z : ℝ) (hz : 0 ≤ z) := footEq hw (stays hw hk' hz hf)
  have hh : u (b-a+a) = after W κ (u a) (b-a) := by
    apply continueRight hw hk (translate hu a) (sub_nonneg.mpr hab) (by simp [afterZero])
    intro z hz
    rw [velocity,he _ hz.1]
    exact afterODE hk' W _ _
  rw [sub_add_cancel] at hh
  rw [hh]
  exact he _ (sub_nonneg.mpr hab)

end Arc

end
end Manuscript
