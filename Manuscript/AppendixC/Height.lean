-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Directions

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def norm4 (a : Five) (D : Data) (y : ℝ) :=
  weighted (a.init D y) (a.G D 3) (a.G D 3)
def penalty (a : Five) (D : Data) (y : ℝ) := P D y * norm4 a D y

lemma sizeS (h : fine D y A a) :
    X y/2 ≤ sumPos D a.u.k a.u.j ∧ sumPos D a.u.k a.u.j ≤ 7*X y := by
  obtain ⟨hl,he,_⟩ := center h.1
  obtain ⟨_,hu,_⟩ := pivotCost h.1 (i:=a.u.b) (by simp)
  have hx : 0 < X y := exp_pos _
  have hd := (Geometry.small h.1.2.2.1).2.2.2
  exact ⟨hl,by linarith [(abs_le.mp he).2,
    mul_le_mul_of_nonneg_right hd hx.le,mul_le_mul_of_nonneg_left hu (sq_nonneg rho),
    mul_le_mul_of_nonneg_right (by nlinarith [rho_sq] : rho^2 ≤ 6) hx.le]⟩

lemma posS (h : fine D y A a) : 0 < sumPos D a.u.k a.u.j :=
  lt_of_lt_of_le (half_pos (show 0 < X y from exp_pos y)) (sizeS h).1

lemma lastClose (h : fine D y A a) (l : Fin 7) :
    |sumPos D a.u.k a.u.j * weighted (a.init D y) (dirs (a.G D) l) (a.G D 3) -
      expectations l| ≤ 1/1000 :=
  (lastDiff h.1 l).trans (by linarith [h.2])

lemma lastNorm (h : fine D y A a) :
    5999/1000 ≤ sumPos D a.u.k a.u.j * norm4 a D y ∧
      sumPos D a.u.k a.u.j * norm4 a D y ≤ 6001/1000 := by
  have hh : |sumPos D a.u.k a.u.j * norm4 a D y - 6| ≤ 1/1000 := lastClose h 0
  constructor <;> linarith [abs_le.mp hh]

lemma normPos (h : fine D y A a) : 0 < norm4 a D y :=
  pos_of_mul_pos_right (by linarith [(lastNorm h).1] :
    0 < sumPos D a.u.k a.u.j * norm4 a D y) (posS h).le

lemma fineDelta (h : fine D y A a) : δ y ≤ 1/1000000000 := by
  have he := h.2
  unfold e at he
  nlinarith [(eSmall h.1).2.2.1,h.1.2.2.2.1]

lemma penaltyBounds (h : fine D y A a) :
    0 < penalty a D y ∧ penalty a D y ≤ 1/100000 := by
  have hp := h.1.2.2.2.2.1
  have hc := h.1.2.2.2.2.2.1
  have hx : 0 < X y := exp_pos _
  have hn := normPos h
  unfold penalty
  refine ⟨mul_pos (by linarith) hn,?_⟩
  have ht : P D y ≤ 1/1000000000*sumPos D a.u.k a.u.j := by
    linarith [(sizeS h).1,mul_le_mul_of_nonneg_right (fineDelta h) hx.le]
  linarith [mul_le_mul_of_nonneg_right ht hn.le,(lastNorm h).2]

lemma positiveTerm (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.c)
    (l : Fin 3) (hl : a.phase i = l.castSucc) :
    1/200 ≤ weighted (a.init D y) (a.G D l.castSucc) (a.z D y i) - penalty a D y := by
  have hp := fullStage h.1.1 hi l hl
  have hx : 0 < X y := exp_pos _
  have hv := (skip h.1 (mem_Ico.mp hi).1 l hl 0 (by simp [subsets])).1
  have hs := (bounds h.1 hp 0).2.2
  have hz : X y/10 ≤ a.z D y i 0 := by
    rw [zEq (mem_Ico.mp hp).2,gZero,mul_one,slack]
    linarith [(eSmall h.1).2.2.2.2.2]
  have h₁ := (abs_le.mp (initSize h.1 0)).2
  have ht : |a.init D y 0| ≤ 8*X y := by
    linarith [mul_le_mul_of_nonneg_right h.2 (posS h).le,(sizeS h).2]
  have hu := abs_pos.mpr (right_ne_zero_of_mul (initialSign
    (le_trans (by norm_num : (32:ℝ) ≤ 1000^50) h.1.2.2.1) h.1.1 0).ne')
  have hw : 1/100 ≤ weighted (a.init D y) (a.G D l.castSucc) (a.z D y i) := by
    unfold weighted
    apply le_trans _ (single_le_sum (fun v _ => ?_) (mem_univ (0:Fin 5)))
    · rw [gZero,mul_one,div_mul_eq_mul_div,le_div_iff₀ hu,show beta 0 = 1 by rfl]
      linarith
    rw [zEq (mem_Ico.mp hp).2,hl]
    have ht' := mul_nonneg (div_nonneg (betaPos v).le (abs_nonneg (a.init D y v)))
      (mul_nonneg (bounds h.1 hp v).1 (sq_nonneg (a.G D l.castSucc v)))
    linarith only [ht']
  linarith [(penaltyBounds h).2]

end SeqFive

end
end Manuscript
