-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Orders

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def chargeGap (a : Five) (D : Data) (y : ℝ) (v : Fin 5) :=
  scale a D y v*((a.G D 2 v-a.G D 0 v)*a.G D 2 v)
def limitGap (v : Fin 5) := (ideal 2 v-ideal 0 v)*ideal 2 v

lemma pairError (h : fine D y A a) (v : Fin 5) :
    |chargeGap a D y v-limitGap v| ≤ 1/5 := by
  have hx : |(a.G D 2 v-a.G D 0 v)-(ideal 2 v-ideal 0 v)| ≤ 2/1000 := by
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (closeG h 2 v),abs_le.mp (closeG h 0 v)]
  have hu := (abs_sub (ideal 2 v) (ideal 0 v)).trans
    (add_le_add (idealSize 2 v) (idealSize 0 v))
  have hz := mulErr hx (closeG h 2 v) hu (gLimit h.1 2 v)
  have hv : |(a.G D 2 v-a.G D 0 v)*a.G D 2 v| ≤ 98 := by
    rw [abs_mul]
    apply le_trans (mul_le_mul ((abs_sub _ _).trans (add_le_add (gLimit h.1 2 v)
      (gLimit h.1 0 v))) (gLimit h.1 2 v) (abs_nonneg _) (by norm_num))
    norm_num
  have ha : |scale a D y v-1| ≤ 1/1000 := by
    obtain ⟨h₁,h₂⟩ := scaleRange h v
    rw [abs_le]; constructor <;> linarith
  have ht := mulErr ha hz (by norm_num : |(1:ℝ)| ≤ 1) hv
  rw [one_mul] at ht
  exact ht.trans (by norm_num)

theorem pairValues :
    2*limitGap 1+limitGap 2 = 2 ∧ limitGap 3+limitGap 4 = rho^2*(3-rho) := by
  change 2*((1- -rho)*1)+(1-rho^2)*1 = 2 ∧ (-rho-rho)* -rho+(-rho- -rho^2)* -rho = _
  constructor
  · linarith [rho_sq]
  ring

lemma pairPositive (h : fine D y A a) :
    0 ≤ 2*chargeGap a D y 1+chargeGap a D y 2 ∧
    0 ≤ chargeGap a D y 3+chargeGap a D y 4 := by
  have hc : 2 ≤ rho^2*(3-rho) := by
    have he := mul_le_mul (by nlinarith [rho_gt_two] : (4:ℝ) ≤ rho^2)
      (by linarith [rhoPrecise.2] : 1/2 ≤ 3-rho) (by norm_num) (sq_nonneg _)
    linarith
  constructor
  · linarith [pairValues.1,abs_le.mp (pairError h 1),abs_le.mp (pairError h 2)]
  linarith [pairValues.2,abs_le.mp (pairError h 3),abs_le.mp (pairError h 4)]

end SeqFive

end
end Manuscript
