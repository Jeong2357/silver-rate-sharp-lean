-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.LastTable

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def point (u : Split) (l : Fin 3) : ℕ := ![u.a,u.b,u.c] l
lemma pointMem (u : Split) (l : Fin 3) : point u l ∈ ({u.a,u.b,u.c} : Finset ℕ) := by
  fin_cases l <;> simp [point]

lemma stage (h : a.valid D y A) (l : Fin 3) (hl : a.phase i = l.castSucc) :
    i < point a.u l ∧ point a.u l < a.u.j ∧
      ∀ w ∈ ({a.u.a,a.u.b,a.u.c} : Finset ℕ), i < w → point a.u l ≤ w := by
  obtain ⟨_,_,_,ha,hb,hc,_⟩ := h.1.1
  unfold Five.phase at hl
  fin_cases l <;> split_ifs at hl <;> first | (exact (by decide : ¬ (3:Fin 4) = 2) hl |>.elim) | (simp [point]; omega) | (exfalso;revert hl;decide)

lemma stageNext (h : a.valid D y A) (l : Fin 3) (hl : a.phase i = l.castSucc) (v : Fin 5) :
    if point a.u l ∈ subsets a.u v then a.nextV v i = point a.u l
    else point a.u l < a.nextV v i := by
  obtain ⟨ht,hj,hu⟩ := stage h l hl
  have hh := ht.trans hj
  have hs : ∀ w ∈ insert a.u.j (subsets a.u v), w ≤ a.u.j := by
    intro w hw
    rcases mem_insert.mp hw with rfl|hw
    · exact le_rfl
    exact (mem_Ioo.mp (memPiv h v hw).1).2.le
  have hn : a.nextV v i ∈ insert a.u.j (subsets a.u v) := nxtMem hs (mem_insert_self _ _) hh
  have hb : point a.u l ≤ a.nextV v i := by
    rcases mem_insert.mp hn with he|he
    · exact hj.le.trans_eq he.symm
    exact hu _ (subPiv _ _ he) (nextMem h v hh).1
  split
  · rename_i hm
    exact hb.antisymm' (nxtLe (mem_insert_of_mem hm) ht)
  rename_i hm
  exact lt_of_le_of_ne hb (by intro he; rw [← he] at hn; exact hm ((mem_insert.mp hn).resolve_left hj.ne))

lemma maskEq (h : a.valid D y A) (l : Fin 3) (v : Fin 5) :
    mask l v = if point a.u l ∈ subsets a.u v then 0 else 1 := by
  obtain ⟨_,_,_,ha,hb,_,_⟩ := h.1.1
  fin_cases l <;> fin_cases v <;> simp [mask,point,subsets,ha.ne,ha.ne',hb.ne,hb.ne',
    (ha.trans hb).ne,(ha.trans hb).ne']

lemma skip (h : precise D y A a) (hk : a.u.k ≤ i) (l : Fin 3) (hl : a.phase i = l.castSucc)
    (v : Fin 5) (hm : point a.u l ∉ subsets a.u v) :
    X y/8 ≤ a.ξ (a.nextV v i) i ∧ 1+P D y ≤ a.ξ (a.nextV v i) i := by
  have hn := stageNext h.1 l hl v
  rw [if_neg hm] at hn
  obtain ⟨ht,hj,_⟩ := stage h.1 l hl
  have he : D.b (point a.u l) ≤ sumPos D i (a.nextV v i) :=
    (le_max_left _ _).trans (single_le_sum (f:=fun w => max (D.b w) 0)
      (fun _ _ => le_max_right _ _) (mem_Ioo.mpr ⟨ht,hn⟩))
  obtain ⟨hu,_,_⟩ := pivotCost h (pointMem _ l)
  obtain ⟨_,hc,hd,hp,_,hx⟩ := eSmall h
  have hh := (abs_le.mp (nearXi h v hk (ht.trans hj))).1
  have hq := h.2.2.2.2.2.1
  unfold e at hc
  constructor <;> linarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ X y)]

end SeqFive

end
end Manuscript
