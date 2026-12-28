-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.AnyPower

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma lateRecord (a : ℕ → ℝ) (h : ¬BddAbove (Set.range a)) (k : ℕ) :
    ∃ n ≥ k, 2 ≤ a n ∧ ∀ i ≤ n, a i ≤ a n := by
  obtain ⟨b,hb⟩ := (Set.finite_Iic k).image a |>.bddAbove
  obtain ⟨_,⟨j,rfl⟩,hj⟩ := not_bddAbove_iff.mp h (max b 2)
  obtain ⟨n,hn,hm⟩ := exists_max_image (Iic j) a ⟨j,mem_Iic.mpr le_rfl⟩
  have h₁ := hj.trans_le (hm j (mem_Iic.mpr le_rfl))
  refine ⟨n,?_,(le_max_right _ _).trans h₁.le,fun i hi => hm i
    (mem_Iic.mpr (hi.trans (mem_Iic.mp hn)))⟩
  by_contra! hnk
  exact ((le_max_left _ _).trans_lt h₁).not_ge (hb ⟨n,hnk.le,rfl⟩)

theorem anytimeOfCount : CountBound → LastIterateBounds → AnytimeLowerBound := by
  intro counting last
  obtain ⟨c,hc,hr⟩ := recordFloor counting last
  refine ⟨c,hc,?_⟩
  intro L hL h
  let a := fun i => h i*L
  apply Set.infinite_of_forall_exists_gt
  intro k
  by_cases hb : BddAbove (Set.range a)
  · obtain ⟨b,hb⟩ := hb
    obtain ⟨m,hm⟩ := boundedFloor (b:=b) hc
    let n := max m k + 1
    refine ⟨n,⟨by unfold n;omega,?_⟩,by unfold n;omega⟩
    apply le_trans _ (RScale hL _ false)
    exact hm n (by unfold n;omega) _ (fun i => hb ⟨i.val,rfl⟩)
  obtain ⟨n,hn,hm,hh⟩ := lateRecord a hb k
  refine ⟨n+1,⟨Nat.succ_pos _,?_⟩,by omega⟩
  apply le_trans _ (RScale hL _ false)
  exact hr n _ hm (fun i => hh i.val (Nat.le_of_lt_succ i.isLt))

end
end Manuscript
