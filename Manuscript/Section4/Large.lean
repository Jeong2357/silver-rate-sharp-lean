-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Exceptional
import Manuscript.Section5.JumpBudget

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma smallExponent {ε q : ℝ} (he : 0 < ε) (hq : 0 < q) :
    ∃ x ≥ (1:ℝ), ∀ z ≥ x, z^(-q) ≤ ε := by
  refine ⟨max 1 ((ε⁻¹)^(q⁻¹)),le_max_left _ _,?_⟩
  intro z hz
  have hp := zero_lt_one.trans_le ((le_max_left _ _).trans hz)
  have hh := rpow_le_rpow (by positivity) ((le_max_right _ _).trans hz) hq.le
  rw [← rpow_mul (by positivity),inv_mul_cancel₀ hq.ne',rpow_one] at hh
  rw [rpow_neg hp.le]
  exact (one_div_le_one_div_of_le (inv_pos.mpr he) hh |>.trans_eq (by simp)) |>.trans'
    (by rw [one_div])

lemma starLarge {t H s : ℝ} (ht : star t H) (hs : 0 < s) (hh : exp s * s^32 < H) : s < t := by
  by_contra! h
  exact hh.not_ge (ht.2.symm.trans_le (mul_le_mul (exp_le_exp.mpr h)
    (pow_le_pow_left₀ ht.1.le h _) (pow_nonneg ht.1.le _) (exp_pos _).le))

lemma starBelow {t H : ℝ} (ht : star t H) (hh : exp 1 < H) : t < log H := by
  have hv := starLarge ht one_pos (by simpa using hh)
  exact (lt_log_iff_exp_lt ((exp_pos _).trans hh)).mpr
    ((lt_mul_of_one_lt_right (exp_pos _) (one_lt_pow₀ hv (by decide : (32:ℕ) ≠ 0))).trans_eq ht.2)

lemma weightPos {D : Data} {B M : ℝ} (hd : D.std B M) (s t : ℝ) (f : ℕ → ℝ) (hf : ∀ v, 0 ≤ f v) :
    0 ≤ weight D s t f := by
  unfold weight Data.avg expectation
  apply sum_nonneg
  intro i _
  apply mul_nonneg (hd.2.2.2.2.2.1.1.1 i)
  exact sum_nonneg fun _ hv => mul_nonneg (rpow_pos_of_pos (mem_filter.mp hv).2.1 _).le (hf _)

end
end Manuscript
