-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Stages

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def mix (a : Five) (i : ℕ) (l : Fin 3) := min 1 (a.ξ (point a.u l) i)

lemma mixRange (h : a.valid D y A) (hi : i ∈ Ico a.u.k a.u.c)
    (l : Fin 3) (hl : a.phase i = l.castSucc) : mix a i l ∈ Set.Icc (0:ℝ) 1 := by
  have hm : point a.u l ∈ ({a.u.a,a.u.b,a.u.c,a.u.j} : Finset ℕ) := by
    fin_cases l <;> simp [point]
  have hp := ((h.2 _ hm).2.2 _ (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(stage h l hl).1⟩)).1
  exact ⟨le_min zero_le_one hp.le,min_le_left _ _⟩

lemma selected (h : a.valid D y A) (hi : i ∈ Ico a.u.k a.u.c)
    (l : Fin 3) (hl : a.phase i = l.castSucc) (v : Fin 5) (hm : point a.u l ∈ subsets a.u v) :
    a.g D y i v = mix a i l * a.G D l.castSucc v ∧
    (mix a i l < 1 → a.z D y i v = 0) := by
  have hn := stageNext h l hl v
  rw [if_pos hm] at hn
  obtain ⟨ht,hj,_⟩ := stage h l hl
  have hp := xiPos h v (mem_Ico.mp hi).1 (ht.trans hj)
  rw [hn] at hp
  have he : a.g D y i v = mix a i l * a.G D l.castSucc v := by
    simp [Five.g,hn,hl,hj.ne,max_eq_right hp.le,mix]
  refine ⟨he,?_⟩
  intro hc
  have hm' : a.ξ (point a.u l) i < 1 := (min_lt_iff.mp hc).resolve_left (by simp)
  rw [Five.z,Pi.sub_apply,he,Five.x,if_neg (ht.trans hj).ne,hn,hl,mix,min_eq_right hm'.le,sub_self]

lemma full (h : precise D y A a) (hi : i ∈ Ico a.u.k a.u.c)
    (l : Fin 3) (hl : a.phase i = l.castSucc) (v : Fin 5) (hm : point a.u l ∉ subsets a.u v) :
    a.g D y i v = a.G D l.castSucc v := by
  have ht := (skip h (mem_Ico.mp hi).1 l hl v hm).2
  have hp := h.2.2.2.2.1
  rw [Five.g,hl]
  rw [min_eq_left (le_trans _ (le_max_right _ _)),one_mul]
  split <;> linarith

lemma interp (h : precise D y A a) (hi : i ∈ Ico a.u.k a.u.c)
    (l : Fin 3) (hl : a.phase i = l.castSucc) :
    a.g D y i = mix a i l • a.G D l.castSucc +
       (1-mix a i l) • (mask l * a.G D l.castSucc) := by
  ext v
  simp only [Pi.add_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul,maskEq h.1]
  split
  · rename_i hm
    rw [(selected h.1 hi l hl v hm).1];ring
  rename_i hm
  rw [full h hi l hl v hm];ring

end SeqFive

end
end Manuscript
