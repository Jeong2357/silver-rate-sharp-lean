-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.TagProof
import Manuscript.AppendixA.NoEscape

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

variable {D : Data} {y B M : ℝ} {k j : ℕ}

lemma wideData (hd : D.std B M) (hm : 16 ≤ M) (hy : 1000000000 ≤ y) (hh : y < log D.H) :
    wide (Y D y) D.κ ∧ y ≤ log (Y D y) ∧ 2 ≤ Λ D y := by
  obtain ⟨hl,hp,hk⟩ := sizeLambda hd.2.2.1 hd.2.1 (hm.trans hd.2.2.2.2.1.2.1) (by linarith) hh
  have hw : y ≤ log (Y D y) :=
    (le_log_iff_exp_le hp).mpr (le_mul_of_one_le_right (exp_pos y).le (by linarith : 1 ≤ Λ D y))
  exact ⟨⟨one_lt_exp_iff.mpr (by linarith : 0 < y) |>.trans_le ((le_log_iff_exp_le hp).mp hw),
    hy.trans hw,hk.le⟩,hw,hl⟩

lemma runBound {x g : ℕ → Plane} (h : wide (Y D y) D.κ) (hr : planeRun D y k j x g)
    (i : ℕ) (hi : i ∈ Ico k j) (hg : g i ≠ tip (Y D y)) : ‖x i‖ ≤ √(Y D y) := by
  have hk := h.1.le.trans h.2.2
  obtain ⟨u,h₀,hu⟩ := fullFlow (velLip h.1 hk) (start (Y D y))
  have hh := underCurve h.1 hk hu (h₀.trans hr.1.symm) hr i hi
  have hp : positive (u 0) := by rw [h₀]; exact startPos h.1
  obtain ⟨hx,he⟩ := hr.2.1 i hi
  have ht := timeEq h.1 hk hu hp (hx 0)
  obtain ⟨hn,hv⟩ := normBelow h.1 hx (staysPositive h.1 hk hu hp _) ht.symm hh
    (by rw [footEq h.1 he];exact hg)
  exact hv.trans (onCurveBound h hu h₀ hn)

theorem arcSmall : ArcControl := by
  intro B _
  refine ⟨1000000000,by norm_num,16,by norm_num,?_⟩
  intro D hd y hy hh k j _ _ x g hr
  exact runBound (wideData hd le_rfl hy hh).1 hr

end Arc

end
end Manuscript
