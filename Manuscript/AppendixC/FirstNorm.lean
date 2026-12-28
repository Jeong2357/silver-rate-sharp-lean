-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.FirstHeight

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma normStart (h : fine D y A a) :
    sumPos D a.u.k a.u.j/2 ≤ ‖(a.block D y).x a.u.k‖^2 := by
  rw [normInitial (le_trans (by norm_num : (32:ℝ) ≤ 1000^50) h.1.2.2.1) h.1.1]
  apply le_trans _ (single_le_sum (fun v _ => mul_nonneg (betaPos v).le (abs_nonneg _))
    (mem_univ (0:Fin 5)))
  rw [show beta 0 = 1 by rfl,one_mul]
  have ht := (abs_le.mp (initSize h.1 0)).1
  linarith [mul_le_mul_of_nonneg_right h.2 (posS h).le,posS h]

lemma normRow (h : fine D y A a) {z : Row} {C : ℝ}
    (hz : ∀ v, |z v| ≤ C) :
    sumPos D a.u.k a.u.j * ‖embed (a.init D y) z‖^2 ≤ 7*C^2 := by
  have he : sumPos D a.u.k a.u.j*norm4 a D y ≤ 7 := by linarith [(lastNorm h).2]
  apply le_trans _ (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  rw [← real_inner_self_eq_norm_sq,embedDot,weighted,norm4,weighted,mul_assoc, sum_mul]
  apply mul_le_mul_of_nonneg_left _ (posS h).le
  apply sum_le_sum
  intro v _
  rw [show a.G D 3 v = 1 by rfl,mul_one,mul_one,mul_assoc,← sq,← sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hz _) _)
    (div_nonneg (betaPos v).le (abs_nonneg _))

lemma slackSize (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j) (v : Fin 5) :
    slack a D y i v ≤ 2*sumPos D a.u.k a.u.j := by
  obtain ⟨hk,hj⟩ := mem_Ico.mp hi
  have hh : sumPos D i (a.nextV v i) ≤ sumPos D a.u.k a.u.j :=
    sum_le_sum_of_subset_of_nonneg (Ioo_subset_Ioo hk (nextMem h.1.1 v hj).2.1)
      (fun _ _ _ => le_max_right _ _)
  have he : A*δ y ≤ 1/2 := by
    have hu := h.2
    unfold e at hu
    linarith [(eSmall h.1).2.2.1]
  unfold slack
  linarith only [hh,mul_le_mul_of_nonneg_right he (show 0 ≤ X y from (exp_pos _).le),
    (bounds h.1 hi v).2.1,(abs_le.mp (nearXi h.1 v hk hj)).2,(sizeS h).1]

lemma normPair (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j) :
    let b := a.block D y
    X y*‖b.g i‖ ≤ 100*‖b.x a.u.k‖ ∧ ‖b.z i‖ ≤ 100*‖b.x a.u.k‖ := by
  have hg (v : Fin 5) : |a.g D y i v| ≤ 7 := by
    change |cutoff a D y i v*a.G D (a.phase i) v| ≤ 7
    rw [abs_mul,abs_of_nonneg (bounds h.1 hi v).2.1]
    exact (mul_le_mul (bounds h.1 hi v).2.2 (gLimit h.1 _ _) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  have hz (v : Fin 5) : |a.z D y i v| ≤ 14*sumPos D a.u.k a.u.j := by
    rw [zEq (mem_Ico.mp hi).2,abs_mul,abs_of_nonneg (bounds h.1 hi v).1]
    exact (mul_le_mul (slackSize h hi v) (gLimit h.1 _ _) (abs_nonneg _)
      (by linarith [posS h])).trans_eq (by ring)
  let b := a.block D y
  let S := sumPos D a.u.k a.u.j
  have hs : 0 < S := posS h
  have hn : S/2 ≤ ‖b.x a.u.k‖^2 := normStart h
  have h₁ : S*‖b.g i‖^2 ≤ 7*7^2 := normRow h hg
  have h₂ : S*‖b.z i‖^2 ≤ 7*(14*S)^2 := normRow h hz
  have hx : X y ≤ 2*S := by change X y ≤ 2*sumPos D a.u.k a.u.j; linarith [(sizeS h).1]
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h₁ hs.le,hn,hs]
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hs
  linarith only [h₂,mul_le_mul_of_nonneg_left hn hs.le,sq_nonneg S]

end SeqFive

end
end Manuscript
