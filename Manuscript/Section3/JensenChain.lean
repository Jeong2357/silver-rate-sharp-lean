-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Quadratics

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Reduction
lemma jensenChain {n : ℕ} {κ ε : ℝ} {h : Fin n → ℝ} {w : Time n → ℝ}
    (hk : 1 ≤ κ) (_he : 0 < ε) (hw : random κ ε h w)
    (t : ℝ) (ht : t ∈ Set.Icc (1/κ) 1) (hn : ∀ i, 1-t*h i ≠ 0) :
    let q := fun i : Time n => quadraticMultiplier t ((List.ofFn h).take i.val)
    prefixSum h w (fun b => log |1-t*b|) = expectation w (fun i => log |q i|) ∧
    expectation w (fun i => log |q i|) ≤ log (expectation w (fun i => |q i|^2))/2 ∧
    log (expectation w (fun i => |q i|^2))/2 ≤ -(log (1/ε))/2 := by
  let q := fun i : Time n => quadraticMultiplier t ((List.ofFn h).take i.val)
  have hq (i : Time n) : q i ≠ 0 ∧
      (((List.ofFn h).take i.val).map fun b => log |1-t*b|).sum = log |q i| := by
    apply logWord
    intro b hb
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hb)
    exact hj ▸ hn j
  let m := expectation w (fun i => q i^2)
  have hm : m ≤ ε := quadratic_random hk hw ht
  have hp : 0 < m := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
      by_contra! hneg
      have := sum_nonpos (s := univ) (fun i _ => hneg i)
      linarith [hw.1.2]
    apply lt_of_lt_of_le (mul_pos hi (sq_pos_of_ne_zero (hq i).1))
    exact single_le_sum (f := fun j => w j * q j ^ 2)
      (fun j _ => mul_nonneg (hw.1.1 j) (sq_nonneg _)) (mem_univ i)
  have hd : expectation w (fun i => q i^2/m) ≤ 1 := by
    simp only [expectation, ← mul_div_assoc, ← sum_div]
    exact (div_le_one hp).mpr le_rfl
  have hj := jensenLog hw.1 (fun i _ => div_pos (sq_pos_of_ne_zero (hq i).1) hp) hd
  have heq (i : Time n) : log (q i^2/m) = 2 * log |q i| - log m := by
    rw [log_div (pow_ne_zero _ (hq i).1) hp.ne',log_pow,log_abs]; norm_num
  simp only [expectation,heq,mul_sub,← mul_assoc,Finset.sum_sub_distrib,
    ← Finset.sum_mul,hw.1.2,one_mul] at hj
  simp_rw [mul_comm (w _) 2,mul_assoc] at hj
  rw [← Finset.mul_sum] at hj
  dsimp only
  simp only [sq_abs,one_div,log_inv,neg_neg]
  refine ⟨?_,?_,div_le_div_of_nonneg_right (log_le_log hp hm) (by norm_num)⟩
  · unfold prefixSum expectation
    exact sum_congr rfl fun i _ => congrArg (w i * ·) (hq i).2
  change expectation w (fun i => log |q i|) ≤ log m/2
  unfold expectation
  linarith only [hj]
end Reduction

end
end Manuscript
