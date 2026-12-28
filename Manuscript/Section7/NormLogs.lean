-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.InitialLog

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma normLogs {B M t : ℝ} (hd : D.std B M) (ht : star t D.H) (hy : y ≤ t)
    (h : fine D y A a) (hl : Λ D y = y^8) :
    let w := theta D y a.u
    log (mgf w)-log (mgf (-w))-2*(K A+4)*y^(-8:ℤ) ≤ 2*(a.block D y).gain a.u.k a.u.j := by
  let w := theta D y a.u
  let b := a.block D y
  let m := exp (K A*y^(-8:ℤ))*D.b a.u.j
  have hj : 0 < D.b a.u.j := (exp_pos _).trans (mem_filter.mp h.1.1.1.1.2.1).2
  have hm : 0 < m := mul_pos (exp_pos _) hj
  obtain ⟨hu,hu',_⟩ := endPos hd ht hy h
  have hz : 0 < y^(-8:ℤ) := zpow_pos (lt_of_lt_of_le (by norm_num) h.1.2.2.1) _
  have he : log (D.b a.u.j)-log (a.hbar D y) ≤ 4*y^(-8:ℤ) := by
    apply logGap hj hu
    linarith [(abs_le.mp (endError hd ht h.1.2.2.1 hy h.1.1)).1,
      mul_le_mul_of_nonneg_left hu' hz.le,mul_pos hz hu]
  have hn := normInitial (le_trans (by norm_num) h.1.2.2.1) h.1.1
  have hk : 0 < ‖b.x a.u.k‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
    rw [zero_pow (by decide : 2 ≠ 0),show ‖b.x a.u.k‖^2 = _ from hn]
    exact sum_pos (fun i _ => mul_pos (betaPos _) (initAbs h i)) univ_nonempty
  have hp : ‖b.x a.u.k‖^2 ≤ m*mgf (-w) := by
    rw [show ‖b.x a.u.k‖^2 = _ from hn,mgf,mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_left_comm m]
    exact mul_le_mul_of_nonneg_left (initExp h hl i) (betaPos _).le
  have hq : a.hbar D y ^ 2 * mgf w ≤ m*‖b.x a.u.j‖^2 := by
    rw [show ‖b.x a.u.j‖^2 = _ from normEnd a D y,mul_left_comm m]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [← mul_div_assoc,le_div_iff₀ (initAbs h i)]
    have hh : exp (w i)*|a.init D y i| ≤ m := by
      rw [mul_comm,← le_div_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg]
      exact initExp h hl i
    linarith [mul_le_mul_of_nonneg_left hh (betaPos i).le]
  have hj' : 0 < ‖b.x a.u.j‖ := (norm_nonneg _).lt_of_ne (by
    intro hh
    rw [← hh] at hq
    simp at hq
    exact (mul_pos (pow_pos hu 2) (mgfPos w)).not_ge hq)
  have hp' := log_le_log (pow_pos hk 2) hp
  have hq' := log_le_log (mul_pos (pow_pos hu 2) (mgfPos w)) hq
  have hm' : log m = K A*y^(-8:ℤ)+log (D.b a.u.j) := by
    rw [show m = _ from rfl,log_mul (exp_pos _).ne' hj.ne',log_exp]
  rw [log_mul hm.ne' (mgfPos _).ne',hm',log_pow] at hp'
  rw [log_mul hm.ne' (pow_pos hj' 2).ne',hm',log_mul (pow_pos hu 2).ne' (mgfPos _).ne',
    log_pow,log_pow] at hq'
  change log (mgf w)-log (mgf (-w))-_ ≤ 2*log (‖b.x a.u.j‖/‖b.x a.u.k‖)
  rw [log_div hj'.ne' hk.ne']
  push_cast at hp' hq'
  linarith only [hp',hq',he]

end SeqFive

end
end Manuscript
