-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.PairGap

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def cutoff (a : Five) (D : Data) (y : ℝ) (i : ℕ) (v : Fin 5) :=
  min 1 (max 0 (a.ξ (a.nextV v i) i - if a.nextV v i = a.u.j then P D y else 0))
def slack (a : Five) (D : Data) (y : ℝ) (i : ℕ) (v : Fin 5) :=
  a.ξ (a.nextV v i) i - cutoff a D y i v

lemma bounds (h : precise D y A a) (hi : i ∈ Ico a.u.k a.u.j) (v : Fin 5) :
    0 ≤ slack a D y i v ∧ cutoff a D y i v ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨hk,hj⟩ := mem_Ico.mp hi
  have hx := xiPos h.1 v hk hj
  have hp := h.2.2.2.2.1
  unfold slack cutoff
  refine ⟨sub_nonneg.mpr ((min_le_right _ _).trans (max_le hx.le ?_)),
    le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  split <;> linarith

lemma zEq (hi : i < a.u.j) (D : Data) (y : ℝ) (v : Fin 5) :
    a.z D y i v = slack a D y i v*a.G D (a.phase i) v := by
  rw [Five.z,Pi.sub_apply,Five.x,if_neg hi.ne,slack,sub_mul]
  rfl

lemma eqNext {v w : Fin 5} (h : ∀ l > i, l ∈ subsets a.u v ↔ l ∈ subsets a.u w) :
    a.nextV v i = a.nextV w i := by
  have he : (insert a.u.j (subsets a.u v)).filter (i < ·) =
      (insert a.u.j (subsets a.u w)).filter (i < ·) := by
    ext l;by_cases hi : i < l
    · simp [hi,h l hi]
    simp [hi]
  rw [Five.nextV,Five.nextV,nxt,nxt,he]

lemma nextPairs (hi : a.u.a ≤ i) : a.nextV 1 i = a.nextV 2 i ∧ a.nextV 3 i = a.nextV 4 i := by
  constructor <;> apply eqNext <;> intro l hl <;> simp [subsets,show l ≠ a.u.a by omega]

lemma equalSlack (hi : a.u.a ≤ i) (D : Data) (y : ℝ) :
    slack a D y i 1 = slack a D y i 2 ∧ slack a D y i 3 = slack a D y i 4 := by
  unfold slack cutoff
  rw [(nextPairs hi).1,(nextPairs hi).2]
  simp

lemma stage2 (h : a.valid D y A) (hl : a.phase i = 2) : a.u.a ≤ i := by
  unfold Five.phase at hl
  split at hl
  · contradiction
  omega

lemma betaPos (v : Fin 5) : 0 < beta v := by fin_cases v <;> norm_num [beta]

lemma fullStage (h : a.valid D y A) (hi : i ∈ Ico a.u.k a.u.c) (l : Fin 3)
    (hl : a.phase i = l.castSucc) : i ∈ Ico a.u.k a.u.j :=
  mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(stage h l hl).1.trans (stage h l hl).2.1⟩

end SeqFive

end
end Manuscript
