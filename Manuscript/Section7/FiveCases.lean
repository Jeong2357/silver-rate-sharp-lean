-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveFactor

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def approx (u : Split) (v : Fin 5) (w : ℕ) :=
  if w ∈ subsets u v then -(if w = u.b ∧ u.c ∈ subsets u v then (1:ℝ) else rho) else 1

lemma factorCases (h : precise D y A a) (v : Fin 5) (i : ℕ) :
    |a.factor D v i - approx a.u v i| ≤ 7*e A y := by
  unfold approx
  split
  case isFalse h' =>
    rw [Five.factor,if_neg h',sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (eSmall h).1.le
  rename_i hi
  obtain ⟨_,_,_,hb,hc,hj,_⟩ := h.1.1.1
  have hm := subPiv _ _ hi
  have hu := (mem_Ioo.mp (memPiv h.1 v hi).1).2
  obtain ⟨ht,_,ht'⟩ := nextMem h.1 v hu
  simp only [mem_insert,mem_singleton] at ht'
  obtain ⟨_,_,_,_,ha',_,hb',_,hc'⟩ := h.2.1
  have hn : a.nextV v i ∈ insert a.u.j (subsets a.u v) := by
    apply nxtMem _ (mem_insert_self _ _) hu
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact le_rfl
    exact (mem_Ioo.mp (memPiv h.1 v hw).1).2.le
  split
  · rename_i he
    have hl : a.nextV v i ≤ a.u.c := nxtLe (mem_insert_of_mem he.2) (by omega)
    apply factorEstimate h v hi zero_le_one (by norm_num)
    rw [show a.nextV v i = a.u.c by omega,he.1]
    exact betweenBC h
  rename_i he
  have hr : rho ≤ 3 := by nlinarith [rho_sq]
  apply factorEstimate h v hi (by linarith [rho_gt_two]) hr
  have eq : a.nextV v i = afterCut D i := by
    simp only [mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl|rfl
    · have hx : a.u.b ∈ subsets a.u v := by
        fin_cases v <;> simp [subsets,hb.ne,(hb.trans hc).ne] at hi ⊢
      have hl : a.nextV v a.u.a ≤ a.u.b := nxtLe (mem_insert_of_mem hx) hb
      omega
    · have hn' : a.nextV v a.u.b ≠ a.u.c := by
        intro hh
        rw [hh] at hn
        exact he ⟨rfl,(mem_insert.mp hn).resolve_left hj.ne⟩
      omega
    · omega
  rw [eq]
  exact smallGap h (subPiv _ _ hi)

lemma approxSize (u : Split) (v : Fin 5) (i : ℕ) : |approx u v i| ≤ 3 := by
  have hp : rho ≤ 3 := by nlinarith [rho_sq]
  unfold approx
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith [rho_gt_two]

lemma approxIdeal (hu : a.u.pivots D y) (v : Fin 5) (l : Fin 4) :
    let x := approx a.u v a.u.a
    let w := approx a.u v a.u.b
    let z := approx a.u v a.u.c
    ![x*(w*z),w*z,z,1] l = ideal l v := by
  obtain ⟨_,_,_,ha,hb,_,_⟩ := hu
  fin_cases v <;> fin_cases l <;>
    simp [approx,subsets,ideal,ha.ne,hb.ne,ha.ne',hb.ne',(ha.trans hb).ne,(ha.trans hb).ne'] <;> ring

end SeqFive

end
end Manuscript
