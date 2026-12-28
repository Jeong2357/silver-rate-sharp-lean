-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Repeat

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma lastRate {k c : ℝ} (h : rate k c true) : rate k c false := by
  intro κ hk L hL ε he he' n hn a ha
  change ε < 1 at he'
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1/2) he'
  have hp : 1 ≤ m := by
    by_contra! hz
    rw [show m = 0 by omega,pow_zero] at hm
    norm_num at hm
  obtain ⟨H,hH⟩ := repeatGuarantee ha he m
  have hv : guarantee κ L (ε^m) H true := by
    intro u
    obtain ⟨i,_,hi⟩ := hH u
    exact ⟨i,by simp,hi⟩
  have hh := h κ hk L hL (ε^m) (by positivity) hm.le (m*n) (Nat.mul_pos hp hn) H hv
  rw [← one_pow m,← div_pow,log_pow,Nat.cast_mul] at hh
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hp : (0:ℝ) < m)
  linarith only [hh]

theorem lastOfMain : ConvexLowerBound → StrongLowerBound → LastIterateBounds := by
  rintro ⟨c,hc,hc'⟩ h
  refine ⟨⟨c,hc,fun L hl n hn a => (hc' L hl n hn a).trans (bestToLast _ _)⟩,?_⟩
  intro k hk
  obtain ⟨d,hd,hd'⟩ := h k hk
  exact ⟨d,hd,hd',lastRate hd'⟩

end
end Manuscript
