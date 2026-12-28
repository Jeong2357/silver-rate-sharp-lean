-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Core

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open MeasureTheory
def tagCount (b u : ℝ) : ℝ := if u ≤ b then 1 else 0
def num (l : List ℝ) (u : ℝ) : ℝ := (l.filter (fun b => decide (u ≤ b))).length

lemma stepInt (b A : ℝ) (hA : 0 < A) :
    (∫ u in (0:ℝ)..A, tagCount b u) = min (max b 0) A := by
  have he : tagCount b = (Set.Iic b).indicator (fun _ => (1:ℝ)) := by
    ext u
    simp [tagCount,Set.indicator]
  rw [he, intervalIntegral.integral_of_le hA.le,setIntegral_indicator measurableSet_Iic,
    show Set.Ioc 0 A ∩ Set.Iic b = Set.Ioc 0 (min A b) by ext; simp,
    setIntegral_const,volume_real_Ioc,smul_eq_mul,mul_one,sub_zero]
  grind

lemma tagInt (b a A : ℝ) : IntervalIntegrable (tagCount b) volume a A := by
  have ha : Antitone (tagCount b) := by
    intro i j hij
    simp only [tagCount]
    split_ifs <;> linarith
  exact ha.intervalIntegrable

lemma numCons (l : List ℝ) (b : ℝ) : num (b::l) = fun u => tagCount b u + num l u := by
  ext u
  simp only [num,tagCount,List.filter_cons]
  by_cases hu : u ≤ b <;> simp [hu,add_comm]

lemma numInt (l : List ℝ) (a A : ℝ) : IntervalIntegrable (num l) volume a A := by
  induction l with
  | nil => rw [show num [] = fun _ => 0 by ext; simp [num]]; exact intervalIntegrable_const
  | cons b l ih =>
    rw [numCons]
    exact (tagInt _ _ _).add ih

lemma numEq (l : List ℝ) (A : ℝ) (hA : 0 < A) :
    (∫ u in (0:ℝ)..A, num l u) = (l.map fun b => min (max b 0) A).sum := by
  induction l with
  | nil => simp [num]
  | cons b l ih =>
    rw [numCons, intervalIntegral.integral_add (tagInt _ _ _) (numInt _ _ _),stepInt b A hA,ih]
    simp

lemma NInt {n : ℕ} (h : Fin n → ℝ) (w : Time n → ℝ) (a A : ℝ) :
    IntervalIntegrable (N h w) volume a A := by
  have ht := IntervalIntegrable.sum univ (f:=fun i : Time n => fun u =>
    w i * num ((List.ofFn h).take i.val) u) (fun i _ => (numInt _ a A).const_mul _)
  simpa only [Finset.sum_fn, num] using! ht

theorem layerCake : layer := by
  intro n h w _ A hA
  have ht := intervalIntegral.integral_finsetSum (s:=univ) (f:=fun i : Time n => fun u =>
    w i * num ((List.ofFn h).take i.val) u) (fun i _ => (numInt _ 0 A).const_mul _)
  simp only [intervalIntegral.integral_const_mul,numEq _ A hA] at ht
  exact ht.symm

lemma countEq (D : Data) (i : ℕ) (hi : i ≤ D.n) (A : ℝ) :
    num ((List.ofFn D.h).take i) A = ∑ j ∈ Icc 1 i, tagCount (D.b j) A := by
  induction i with
  | zero => simp [num]
  | succ i ih =>
    rw [sum_Icc_succ_top (by omega),← ih (by omega)]
    have ht : i < (List.ofFn D.h).length := by simpa using hi
    have he : D.b (i+1) = (List.ofFn D.h)[i] := by
      simp [Data.b,List.getElem?_eq_getElem ht]
    rw [he,List.take_succ_eq_append_getElem ht]
    simp only [num,List.filter_append,List.length_append,Nat.cast_add,tagCount]
    by_cases hh : A ≤ (List.ofFn D.h)[i] <;> simp only [List.filter_cons,decide_eq_true_eq,hh,if_true,if_false,List.filter_nil,List.length_nil,List.length_cons,Nat.cast_zero,Nat.cast_add,Nat.cast_one,zero_add]

theorem unitMass : unitEstimate := by
  refine ⟨exp r,exp_pos _,?_⟩
  intro B _ M _ D hD t ht
  obtain ⟨_,hH,_,_,_,hr,_,hbound,_⟩ := hD
  constructor
  · unfold weight Data.avg N expectation
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hr.1.1 _)
    change _ ≤ _ * num ((List.ofFn D.h).take i.val) (exp t)
    dsimp only
    rw [countEq D i.val (by omega),mul_sum,sum_filter]
    apply sum_le_sum
    intro j _
    simp only [tagCount,mul_one,mul_zero]
    split
    next h =>
      have h₀ := (lt_log_iff_exp_lt h.1).mp h.2.1
      rw [if_pos h₀.le,mul_one,rpow_def_of_pos h.1,mul_comm r]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right h.2.2 r_pos.le)
    next => split <;> positivity
  have hb := hbound (exp t) (exp_pos _) ((le_log_iff_exp_le hH).mp ht)
  refine (mul_le_mul_of_nonneg_left hb (exp_pos (r*(t+1))).le).trans_eq ?_
  rw [rpow_def_of_pos (exp_pos _),log_exp,mul_left_comm,← exp_add,
    show r*(t+1)+t*(-r)=r by ring,mul_comm]

end
end Manuscript
