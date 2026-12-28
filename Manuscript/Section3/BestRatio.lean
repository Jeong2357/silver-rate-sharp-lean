-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.StrongRate

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {κ t : ℝ} {n : ℕ} {h : Fin n → ℝ} {v : Bool}

lemma ratioBound (u : Trial 1 0) (hu : u.x ≠ u.o) (h : Fin n → ℝ) (v : Bool) :
    ∃ i : Time n, (v = false → i.val = n) ∧ ENNReal.ofReal (ratio h u i.val) ≤ R 1 h v := by
  have hh : (if v then ⨅ i : Time n, ENNReal.ofReal (ratio h u i.val)
    else ENNReal.ofReal (ratio h u n)) ≤ R 1 h v :=
    le_iSup_of_le u (le_iSup_of_le hu le_rfl)
  cases v
  · exact ⟨Fin.last n,fun _ => rfl,hh⟩
  obtain ⟨i,_,hi⟩ := exists_min_image univ (fun i : Time n => ratio h u i.val) univ_nonempty
  refine ⟨i,by simp,le_trans ?_ hh⟩
  exact le_iInf (fun j => ENNReal.ofReal_le_ofReal (hi j (mem_univ _)))

lemma fromRatio (hk : 1 ≤ κ) (ht : 0 ≤ t) (hr : R 1 h v ≤ ENNReal.ofReal t) :
    guarantee κ 1 (κ*t) h v := by
  intro u
  have hp : 0 < κ := by linarith
  by_cases hh : u.x = u.o
  · refine ⟨Fin.last n,fun _ => rfl,?_⟩
    have he : iterate h u.g u.x n = u.o :=
      Reduction.stationary u hh ((List.ofFn h).take n)
    change ‖iterate h u.g u.x n-u.o‖^2 ≤ _
    rw [he];simp [hh]
  have hc : strong 0 u.f := strongConvexOn_iff_convex.mp
    (StrongConvexOn.mono (by positivity : 0 ≤ 1/κ) (strongConvexOn_iff_convex.mpr u.cvx))
  let u' : Trial 1 0 := ⟨u.d,u.f,u.g,u.o,u.x,u.reg,hc,u.opt⟩
  obtain ⟨i,hi,hb⟩ := ratioBound u' hh h v
  refine ⟨i,hi,?_⟩
  have hu := (ENNReal.ofReal_le_ofReal_iff ht).mp (hb.trans hr)
  change 2*(u.f (iterate h u.g u.x i.val)-u.f u.o)/(1*‖u.x-u.o‖^2) ≤ t at hu
  rw [one_mul,div_le_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hh)) 2)] at hu
  have ht' := (curvatureBounds κ hk u (iterate h u.g u.x i.val)).1.trans hu
  conv at ht' => lhs; lhs; rw [one_div]
  rw [inv_mul_le_iff₀ hp,← mul_assoc] at ht'
  exact ht'

lemma convexLowerStep {c : ℝ} (hc : rate 2 c true) (hn : 1 ≤ n)
    (hk : 2 ≤ κ) (ht : 0 ≤ t) (hkt : κ*t ≤ 1/2) (hr : R 1 h true ≤ ENNReal.ofReal t) :
    c*log 2*κ^r ≤ n := by
  have hg : guarantee κ 1 (1/2) h true := by
    intro u
    obtain ⟨i,hi,hi'⟩ := fromRatio (by linarith : 1 ≤ κ) ht hr u
    exact ⟨i,hi,hi'.trans (mul_le_mul_of_nonneg_right hkt (sq_nonneg _))⟩
  rw [mul_right_comm]
  simpa using hc κ hk 1 one_pos (1/2) (by norm_num) le_rfl n hn h hg

end
end Manuscript
