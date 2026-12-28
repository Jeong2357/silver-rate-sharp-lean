-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Near

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

def nearWeight (D : Data) (v : ℕ) := (log (D.b v))^((-6:ℝ)/5)

lemma nearCase (D : Data) (hs : 4 ≤ s) (ht : s ≤ t) (j : ℕ) :
    (∫ y in s..t, base D y*closeStep D y j) ≤
      8*exp 1*marked D (s-1) (t+1) (nearWeight D) j := by
  have h₁ : 1 ≤ s := by linarith
  have hi := closeInt D j h₁ ht
  let x := log (D.b j)
  by_cases h : 0 < D.b j ∧ x ∈ Set.Ioc (s-1) (t+1)
  · rw [marked,if_pos h]
    have hp : 0 < x := by linarith [h.2.1]
    let C := 2*exp 1*D.b j^r/x
    have hc : 0 < C := div_pos (mul_pos (by positivity) (rpow_pos_of_pos h.1 _)) hp
    let w := 2*margin x
    have hw : 0 < w := mul_pos (by norm_num) (rpow_pos_of_pos hp _)
    have hI : IntervalIntegrable ((Set.Icc (x-w) (x+w)).indicator (fun _ => C)) volume s t := by
      apply (intervalIntegrable_const (c:=C)).mono_fun'
        ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable)
      apply Filter.Eventually.of_forall
      intro y
      simp only [Set.indicator,Real.norm_eq_abs]
      split <;> simp [abs_of_pos hc,hc.le]
    apply le_trans _ ((area (x:=x) ht hc.le hw.le).trans_eq (by
      change 2*(2*x^((-1:ℝ)/5))*C = 8*exp 1*(D.b j^r*x^((-6:ℝ)/5))
      rw [show (-6:ℝ)/5 = -1/5-1 by norm_num,rpow_sub_one hp.ne']
      unfold C
      ring))
    apply intervalIntegral.integral_mono_on ht hi hI
    intro y hy
    simp only [closeStep]
    split
    · rename_i hg
      have hh := (closeWidth (hs.trans hy.1) hg.2).2.2
      have he : y ∈ Set.Icc (x-w) (x+w) := by
        change |y-x| ≤ w at hh
        constructor <;> linarith [abs_le.mp hh]
      rw [Set.indicator_of_mem he,mul_one]
      exact closeBase (hs.trans hy.1) hg.1 hg.2
    rw [mul_zero]
    exact Set.indicator_nonneg (fun _ _ => hc.le) _
  rw [marked,if_neg h,mul_zero]
  apply le_trans _ (show (∫ _y in s..t, (0:ℝ)) ≤ 0 by simp)
  apply intervalIntegral.integral_mono_on ht hi intervalIntegrable_const
  intro y hy
  simp only [closeStep]
  split
  · rename_i hg
    have hv := (closeWidth (hs.trans hy.1) hg.2).1
    apply (h ⟨hg.1,?_⟩).elim
    unfold x
    constructor <;> linarith [abs_lt.mp hv,hy.1,hy.2]
  simp

end Few

end
end Manuscript
