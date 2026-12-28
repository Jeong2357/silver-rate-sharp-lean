-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.FiveBlock

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma cubic {x : ℝ} (hx : |x| ≤ 1) :
    |exp x-exp (-x)-2*x| ≤ |x|^3 := by
  have h₁ := exp_bound hx (by decide : 0 < (3:ℕ))
  have h₂ := exp_bound (by rwa [abs_neg] : |-x| ≤ 1) (by decide : 0 < (3:ℕ))
  norm_num [sum_range_succ,Nat.factorial] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [abs_le.mp h₁,abs_le.mp h₂,show 0 ≤ |x|^3 by positivity]

def mgf (w : Row) := ∑ i, beta i * exp (w i)
lemma mgfPos (w : Row) : 0 < mgf w :=
  sum_pos (fun i _ => mul_pos (betaPos _) (exp_pos _)) univ_nonempty
lemma betaSum : ∑ i, beta i = 6 := by
  simp only [Fin.sum_univ_succ]
  change (1:ℝ)+(2+(1+(1+(1+0)))) = 6
  norm_num

lemma logGap {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x-y ≤ z*y) :
    log x-log y ≤ z := by
  rw [← log_div hx.ne' hy.ne']
  apply (log_le_sub_one_of_pos (div_pos hx hy)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hy]
  linarith

lemma centeredExp (w : Row) (hw : ∑ i, beta i*w i = 0) {d : ℝ}
    (hd : d ≤ 1) (hh : ∀ i, |w i| ≤ d) :
    log (mgf (-w)) - log (mgf w) ≤ d^3 := by
  have he : 6 ≤ mgf w := by
    have ht := sum_le_sum (s:=univ) (fun i _ =>
      mul_le_mul_of_nonneg_left (add_one_le_exp (w i)) (betaPos i).le)
    simp_rw [mul_add,mul_one] at ht
    rw [sum_add_distrib,betaSum,hw,zero_add] at ht
    exact ht
  have hp : 0 ≤ d := (abs_nonneg _).trans (hh 0)
  apply logGap (mgfPos _) (mgfPos _)
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
  have hu (i : Fin 5) : beta i*exp (-w i)-beta i*exp (w i) + 2*(beta i*w i) ≤ d^3*beta i := by
    have hr := (cubic ((hh i).trans hd)).trans (pow_le_pow_left₀ (abs_nonneg _) (hh i) 3)
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp hr).1 (betaPos i).le]
  have hq := sum_le_sum (s:=univ) (fun i _ => hu i)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,hw,← mul_sum,betaSum] at hq
  simpa [mgf] using hq

lemma spread (w : Row) {d : ℝ} (hd : d ≤ 1) (hh : ∀ i, |w i - mean w| ≤ d) :
    2*mean w-d^3 ≤ log (mgf w)-log (mgf (-w)) := by
  let t : Row := fun i => w i - mean w
  have ht : ∑ i, beta i*t i = 0 := by
    simp only [t,mul_sub,sum_sub_distrib,← sum_mul,betaSum,mean];ring
  have h₁ : mgf t = mgf w/exp (mean w) := by
    simp only [mgf,t,exp_sub,Finset.sum_div,mul_div_assoc]
  have h₂ : mgf (-t) = mgf (-w)*exp (mean w) := by
    simp only [mgf,Pi.neg_apply,t,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [show -(w j-mean w) = -w j + mean w by ring,exp_add,mul_assoc]
  have hu := centeredExp t ht hd hh
  rw [h₁,h₂, log_mul (mgfPos _).ne' (exp_pos _).ne',log_div (mgfPos _).ne'
    (exp_pos _).ne', log_exp] at hu
  linarith

end SeqFive

end
end Manuscript
