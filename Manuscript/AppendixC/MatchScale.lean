-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Propagate

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma normEndEq (a : Five) (D : Data) (y : ℝ) :
    ‖(a.block D y).x a.u.j‖^2 = a.hbar D y ^ 2*norm4 a D y := by
  rw [normEnd,norm4,weighted]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [show a.G D 3 v = 1 by rfl,mul_one,mul_one]

lemma endDot (a : Five) (D : Data) (y : ℝ) (z : Row) :
    ⟪embed (a.init D y) z,embed (a.init D y) (a.x D y a.u.j)⟫_ℝ =
    -a.hbar D y*lastPair a D y z := by
  rw [embedDot,endForm,colMul];rfl

lemma hScale {B M t : ℝ} (hd : D.std B M) (ht : star t D.H)
    (hy : y ≤ t) (h : fine D y A a) :
    a.hbar D y*y^(-9:ℤ) ≤ P D y ∧
    e A y * a.hbar D y ≤ (A+100)*y^((-1:ℝ)/100)*X y := by
  have hy' := (Geometry.small h.1.2.2.1).1
  have hp := zero_lt_one.trans_le hy'
  have hx : 0 < X y := exp_pos _
  have hu := (endPos hd ht hy h).2.2.trans h.1.1.1.2.2.1.1.2.2
  have hl := (scaleCentral D t ht (by linarith [hd.2.2.1,hd.2.1]) y ⟨hy',hy⟩).2
  rw [δ,← rpow_mul hp.le,show (-1:ℝ)/50*(-1/2)=1/100 by ring] at hu
  constructor
  · have hh := hu.trans (mul_le_mul_of_nonneg_right
      (show y^((1:ℝ)/100) ≤ y by
        simpa using rpow_le_rpow_of_exponent_le hy' (by norm_num : (1:ℝ)/100 ≤ 1)) hx.le)
    rw [P,hl,zpow_neg]
    norm_num
    field_simp
    linarith
  apply (mul_le_mul_of_nonneg_left hu (eSmall h.1).1.le).trans
  apply le_of_eq
  rw [e,δ,mul_assoc (A+100),mul_assoc (A+100),← mul_assoc _ _ (X y),
    ← rpow_add hp,show (-1:ℝ)/50+1/100= -1/100 by ring]

lemma hundred {L : ℝ} (hp : 0 < L) (hy : 0 < y) (hh : L^100 ≤ y) :
    L*y^((-1:ℝ)/100) ≤ 1 := by
  rw [show (-1:ℝ)/100= -(1/100) by ring,rpow_neg hy.le,← div_eq_mul_inv,
    div_le_one (rpow_pos_of_pos hy _)]
  have he := rpow_le_rpow (pow_nonneg hp.le _) hh (by norm_num : (0:ℝ) ≤ 1/100)
  rw [← rpow_natCast_mul hp.le] at he
  norm_num at he
  exact he

lemma smallZ {B M t C : ℝ} (hd : D.std B M) (ht : star t D.H) (hy : y ≤ t)
    (h : fine D y A a) (hc : 1 ≤ C) (hl : (124000*C*(A+100))^100 ≤ y) :
    620*e A y*a.hbar D y*C ≤ X y/200 := by
  have hp := h.1.2.2.2.1
  have hy' := zero_lt_one.trans_le (Geometry.small h.1.2.2.1).1
  have hx : 0 < X y := exp_pos _
  have hC := zero_lt_one.trans_le hc
  have h₁ := hundred (by positivity) hy' hl
  linarith only [mul_le_mul_of_nonneg_right h₁ hx.le,
    mul_le_mul_of_nonneg_right (hScale hd ht hy h).2 hC.le]

end SeqFive

end
end Manuscript
