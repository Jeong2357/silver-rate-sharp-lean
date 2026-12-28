-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Span

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def lastPair (a : Five) (D : Data) (y : ℝ) (z : Row) :=
  weighted (a.init D y) z (a.G D 3)
lemma linear (a : Five) (D : Data) (y : ℝ) (x z : Row) (b : ℝ) :
    lastPair a D y (x+b • z) = lastPair a D y x + b*lastPair a D y z := by
  simp only [lastPair,weighted,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

lemma lastSub (a : Five) (D : Data) (y : ℝ) (x z : Row) :
    lastPair a D y (x-z) = lastPair a D y x-lastPair a D y z := by
  simp only [lastPair,weighted,Pi.sub_apply]
  rw [← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by ring)

lemma lastBounds (h : fine D y A a) (l : Fin 7) :
    -(norm4 a D y)/4 ≤ lastPair a D y (dirs (a.G D) l) ∧
      lastPair a D y (dirs (a.G D) l) ≤ norm4 a D y := by
  refine ⟨?_,lastMax h l⟩
  have hs : sqrt 2 ≤ 142/100 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hh : -145/100 ≤ expectations l := by
    fin_cases l <;> simp [expectations] <;> linarith
  apply le_of_mul_le_mul_left _ (posS h)
  unfold lastPair
  linarith [(lastNorm h).1,(abs_le.mp (lastClose h l)).1]

lemma gammaNegative (h : fine D y A a) (l : Fin 3) :
    lastPair a D y (a.G D l.castSucc) ≤ 0 := by
  have hs : 14/10 ≤ sqrt 2 := by
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sqrt_nonneg 2]
  have hu (d : Fin 7) (hd : expectations d ≤ -1/2) :
      lastPair a D y (dirs (a.G D) d) ≤ 0 := by
    apply le_of_mul_le_mul_left _ (posS h)
    unfold lastPair
    linarith [(abs_le.mp (lastClose h d)).2]
  fin_cases l
  · exact hu 3 (by change -sqrt 2 ≤ _;linarith)
  · exact hu 2 (by change -sqrt 2 ≤ _;linarith)
  exact hu 1 (by change 2-2*sqrt 2 ≤ _;linarith)

lemma gradBounds (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.c) :
    -(norm4 a D y)/4 ≤ lastPair a D y (a.g D y i) ∧
      lastPair a D y (a.g D y i) ≤ norm4 a D y := by
  obtain ⟨l,hl⟩ := beforeLast h.1.1 hi
  have h₁ : -(norm4 a D y)/4 ≤ lastPair a D y (a.G D l.castSucc) ∧
      lastPair a D y (a.G D l.castSucc) ≤ norm4 a D y := by
    fin_cases l
    · exact lastBounds h 3
    · exact lastBounds h 2
    exact lastBounds h 1
  have h₂ : -(norm4 a D y)/4 ≤ lastPair a D y (mask l*a.G D l.castSucc) ∧
      lastPair a D y (mask l*a.G D l.castSucc) ≤ norm4 a D y := by
    fin_cases l
    · exact lastBounds h 6
    · exact lastBounds h 5
    exact lastBounds h 4
  obtain ⟨ht,ht'⟩ := mixRange h.1.1 hi l hl
  rw [interp h.1 hi l hl,linear,lastPair,rowMul]
  unfold lastPair at *
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁.1 ht,
      mul_le_mul_of_nonneg_left h₂.1 (sub_nonneg.mpr ht')]
  linarith only [mul_le_mul_of_nonneg_left h₁.2 ht,
    mul_le_mul_of_nonneg_left h₂.2 (sub_nonneg.mpr ht')]

end SeqFive

end
end Manuscript
