-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.ArcSpeed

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

lemma alongArc (h : wide W κ) (hu : path W κ u) (h₀ : u 0 = start W)
    (hn : foot W (u b) ≠ tip W) (ht : t ∈ Set.Icc (switchAt W) b) :
    onArc W (u t) ∧ radius W (u t) ≤ radius W (u b) := by
  have hp : positive (u 0) := by rw [h₀];exact startPos h.1
  have hk := h.1.le.trans h.2.2
  have hx : alpha W ≤ u t 0 :=
    (switchPoint h hu h₀).1.symm.trans_le ((strictCoord h.1 hk hu hp 0).monotone ht.1)
  have hb : alpha W ≤ u b 0 := hx.trans ((strictCoord h.1 hk hu hp 0).monotone ht.2)
  have hm := (sqIncreasing h.1 hk hu hp).monotone
  refine ⟨⟨hx,(switchSize h hu h₀).2.1.trans (hm ht.1),
    fun he => hn (staysTip h.1 hk hu he ht.2)⟩,?_⟩
  have hh : lengthSq W (u t) ≤ lengthSq W (u b) := hm ht.2
  rw [lengthSq,lengthSq,max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hb)] at hh
  exact sqrt_le_sqrt hh

lemma growthBound (h : wide W κ) (hu : path W κ u) (h₀ : u 0 = start W)
    (hn : foot W (u b) ≠ tip W) (hb : switchAt W ≤ b) (hr : radius W (u b) ≤ √W) :
    log (radius W (u b)) ≤ log (5*log W)+log W/4+5 := by
  let f := fun t => log (radius W (u t))-rate W*angle W (u t)
  have hp : positive (u 0) := by rw [h₀];exact startPos h.1
  have hx := staysPositive h.1 (h.1.le.trans h.2.2) hu hp
  have hd (t : ℝ) (ht : t ∈ Set.Icc (switchAt W) b) :
      HasDerivAt f (radialRate W κ (u t)/radius W (u t)-rate W*turnRate W (u t)) t :=
    ((radialDiff h.1 hu (hx t)).log (radiusPos h.1 (hx t)).ne').sub
      ((angleStep h.1 hu (hx t) (alongArc h hu h₀ hn ht).1).1.const_mul _)
  have hf : AntitoneOn f (Set.Icc (switchAt W) b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    obtain ⟨ho,hr'⟩ := alongArc h hu h₀ hn (interior_subset hz)
    rw [(hd z (interior_subset hz)).deriv,sub_nonpos,div_le_iff₀ (radiusPos h.1 (hx z))]
    apply (radialLimit h.1 (hx z) κ).trans
    apply (speedLimit h (hx z) (hr'.trans hr)).trans
    rw [mul_assoc,mul_comm (turnRate ..)]
    exact mul_le_mul_of_nonneg_left (turnBound h.1 (hx z) ho).2.2.1 (ratePos h.1).le
  have he := hf (Set.left_mem_Icc.mpr hb) (Set.right_mem_Icc.mpr hb) hb
  have hzero : angle W (u (switchAt W)) = 0 := by simp [angle,(switchPoint h hu h₀).1]
  unfold f at he
  rw [hzero,mul_zero] at he
  have hq := mul_le_mul_of_nonneg_left
    (show angle W (u b) ≤ π/2 from (arctan_lt_pi_div_two _).le) (ratePos h.1).le
  have hl : rate W*(π/2) = log W/4+5 := by unfold rate;have := pi_pos;field_simp;ring
  linarith [log_le_log (radiusPos h.1 (hx _)) (switchSize h hu h₀).1]

end Arc

end
end Manuscript
