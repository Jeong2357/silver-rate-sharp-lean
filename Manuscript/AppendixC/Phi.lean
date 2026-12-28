-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Height

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def score (a : Five) (D : Data) (y : ℝ) (d z : Row) :=
  weighted (a.init D y) d z - penalty a D y
lemma phiLower (a : Five) (D : Data) (y : ℝ) (d : Fin 7) (z : Row) :
    score a D y (dirs (a.G D) d) z ≤ a.phi D y z :=
  le_trans (le_ciSup (Finite.bddAbove_range (fun l => score a D y (dirs (a.G D) l) z)) d)
    (le_max_right _ _)
lemma phiUpper {z : Row} {b : ℝ} (hb : 0 ≤ b) (h : ∀ d : Fin 7,
    score a D y (dirs (a.G D) d) z ≤ b) : a.phi D y z ≤ b :=
  max_le hb (ciSup_le h)

lemma gammaLe (a : Five) (D : Data) (y : ℝ) (l : Fin 4) (z : Row) :
    score a D y (a.G D l) z ≤ a.phi D y z := by
  fin_cases l
  · exact phiLower a D y 3 z
  · exact phiLower a D y 2 z
  · exact phiLower a D y 1 z
  exact phiLower a D y 0 z

lemma hatLe (a : Five) (D : Data) (y : ℝ) (l : Fin 3) (z : Row) :
    score a D y (mask l*a.G D l.castSucc) z ≤ a.phi D y z := by
  fin_cases l
  · exact phiLower a D y 6 z
  · exact phiLower a D y 5 z
  exact phiLower a D y 4 z

lemma blend (b u v z : Row) (t : ℝ) :
    weighted b (t • u+(1-t) • v) z =
      t*weighted b u z + (1-t)*weighted b v z := by
  rw [weighted,weighted,weighted,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma activeLe (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.c)
    (l : Fin 3) (hl : a.phase i = l.castSucc) (z : Row) :
    score a D y (a.g D y i) z ≤ a.phi D y z := by
  obtain ⟨ht,ht'⟩ := mixRange h.1.1 hi l hl
  have h₁ := mul_le_mul_of_nonneg_left (gammaLe a D y l.castSucc z) ht
  have h₂ := mul_le_mul_of_nonneg_left (hatLe a D y l z) (sub_nonneg.mpr ht')
  unfold score at *
  rw [interp h.1 hi l hl,blend]
  linarith only [h₁,h₂]

lemma activeEq (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.c)
    (l : Fin 3) (hl : a.phase i = l.castSucc) :
    a.phi D y (a.z D y i) = score a D y (a.g D y i) (a.z D y i) ∧
    1/200 ≤ a.phi D y (a.z D y i) := by
  have hs : score a D y (a.g D y i) (a.z D y i) =
      score a D y (a.G D l.castSucc) (a.z D y i) := by
    unfold score
    congr 1
    apply sum_congr rfl
    intro v _
    by_cases hm : point a.u l ∈ subsets a.u v
    · obtain ⟨he,hz⟩ := selected h.1.1 hi l hl v hm
      rcases (mixRange h.1.1 hi l hl).2.eq_or_lt with ht|ht
      · rw [he,ht,one_mul]
      rw [hz ht,mul_zero,mul_zero]
    rw [full h.1 hi l hl v hm]
  rw [hs]
  have h₁ := gammaLe a D y l.castSucc (a.z D y i)
  have h₂ := positiveTerm h hi l hl
  refine ⟨le_antisymm (phiUpper (by unfold score;linarith) ?_) h₁,h₂.trans h₁⟩
  intro d
  exact sub_le_sub (maximizes h (fullStage h.1.1 hi l hl) l hl d) le_rfl

end SeqFive

end
end Manuscript
