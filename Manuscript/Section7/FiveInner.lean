-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Mean
import Manuscript.Section7.FiveSteps

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma embedDot (x z r : Row) :
    ⟪embed r x,embed r z⟫_ℝ = weighted r x z := by
  rw [PiLp.inner_apply,weighted]
  apply sum_congr rfl
  intro i _
  have hb : 0 ≤ beta i := by fin_cases i <;> norm_num [beta]
  change (sqrt (beta i/|r i|)*z i)*(sqrt (beta i/|r i|)*x i) = _
  rw [mul_mul_mul_comm,← sq,sq_sqrt (div_nonneg hb (abs_nonneg _))]
  ring

lemma oneSign {x s b : ℝ} (hs : |s| = 1) (hx : 0 < s*x) : b/|x| * x = s*b := by
  have he : s*x = |x| := by
    simpa only [abs_mul,hs,one_mul] using (abs_of_pos hx).symm
  have ht : x ≠ 0 := right_ne_zero_of_mul (ne_of_gt hx)
  have hq : s*s = 1 := by rw [← sq,← sq_abs,hs,one_pow]
  rw [div_mul_eq_mul_div,div_eq_iff (abs_pos.mpr ht).ne',← he]
  linarith only [congrArg (· * (b*x)) hq]

lemma initProd (hy : 32 ≤ y) (h : a.valid D y A) (z : Row) :
    weighted (a.init D y) (a.init D y) z = ∑ i, signs i * beta i * z i := by
  apply sum_congr rfl
  intro i _
  rw [oneSign (s:=signs i) (by fin_cases i <;> norm_num [signs]) (initialSign hy h i)]

lemma endForm (a : Five) (D : Data) (y : ℝ) :
    a.x D y a.u.j = (-a.hbar D y) • a.G D 3 := by
  ext i
  change (if a.u.j = a.u.j then -a.hbar D y else _) = -a.hbar D y * 1
  rw [if_pos rfl,mul_one]

theorem orthogonal (hy : 32 ≤ y) (h : a.valid D y A) :
    (a.block D y).turn a.u.k a.u.j := by
  change ⟪embed (a.init D y) (a.init D y),embed (a.init D y) (a.x D y a.u.j)⟫_ℝ = 0
  rw [embedDot,initProd hy h,endForm]
  exact signCancellation _ rfl rfl rfl

lemma normInitial (hy : 32 ≤ y) (h : a.valid D y A) :
    ‖(a.block D y).x a.u.k‖^2 = ∑ i, beta i * |a.init D y i| := by
  change ‖embed (a.init D y) (a.init D y)‖^2 = _
  rw [← real_inner_self_eq_norm_sq,embedDot,initProd hy h]
  apply sum_congr rfl
  intro i _
  have ht := (abs_of_pos (initialSign hy h i)).symm
  rw [abs_mul,show |signs i| = 1 by fin_cases i <;> norm_num [signs],one_mul] at ht
  rw [← ht];ring

lemma normEnd (a : Five) (D : Data) (y : ℝ) :
    ‖(a.block D y).x a.u.j‖^2 = a.hbar D y ^ 2 * ∑ i, beta i / |a.init D y i| := by
  change ‖embed (a.init D y) (a.x D y a.u.j)‖^2 = _
  rw [← real_inner_self_eq_norm_sq,embedDot,endForm,weighted,mul_sum]
  apply sum_congr rfl
  intro i _
  change _ * (-a.hbar D y * 1) * (-a.hbar D y * 1) = _
  ring

end SeqFive

end
end Manuscript
