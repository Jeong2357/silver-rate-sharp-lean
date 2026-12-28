-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.RarePower

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

def marked (D : Data) (a b : ℝ) (f : ℕ → ℝ) (v : ℕ) :=
  if 0 < D.b v ∧ log (D.b v) ∈ Set.Ioc a b then D.b v ^ r * f v else 0

lemma markedPos (D : Data) (a b : ℝ) {f : ℕ → ℝ} (hf : ∀ v, 0 ≤ f v) (v : ℕ) :
    0 ≤ marked D a b f v := by
  unfold marked
  split
  · rename_i h
    exact mul_nonneg (rpow_pos_of_pos h.1 _).le (hf v)
  exact le_rfl

lemma rareCases (hs : 4 ≤ s) (ht : s ≤ t) (hh : t < log D.H) (j : ℕ) :
    (∫ y in s..t, base D y*rareStep D y j) ≤
      4*(s^((-5:ℝ)/6)*marked D (s-log s) s (fun _ => 1) j +
        s^((-1:ℝ)/30)*marked D s t (deviation D) j +
        base D t*tagCount (D.b j) (X t)) := by
  have h₁ : 1 ≤ s := by linarith
  have hp := zero_lt_one.trans_le h₁
  have hu := mul_nonneg (rpow_pos_of_pos hp ((-5:ℝ)/6)).le
    (markedPos D (s-log s) s (fun _ => zero_le_one) j)
  have hv := mul_nonneg (rpow_pos_of_pos hp ((-1:ℝ)/30)).le
    (markedPos D s t (fun v => (devBounds D v).1) j)
  have hw := mul_nonneg (basePos D (h₁.trans ht)).le
    (show 0 ≤ tagCount (D.b j) (X t) by unfold tagCount;split <;> simp)
  by_cases he : ∃ y ∈ Set.Icc s t, low y ≤ D.b j ∧ ¬regular D j
  · obtain ⟨y,hy,he,hn⟩ := he
    obtain ⟨b,hb,hx,hmax⟩ := maxLow h₁ ⟨y,hy,he⟩
    obtain ⟨hj,hl⟩ := lowerLog hs hb.1 hx
    by_cases hj' : t < log (D.b j)
    · have he' : tagCount (D.b j) (X t) = 1 :=
        if_pos ((lt_log_iff_exp_lt hj).mp hj').le
      apply (boundedRare D j hs (Set.right_mem_Icc.mpr ht) (fun _ h _ => h.2)).trans
      rw [he']
      linarith
    apply (boundedRare D j hs hb hmax).trans
    rcases le_or_gt (log (D.b j)) s with h|h
    · have h' := (lowPower D (h₁.trans hb.1) hx).trans (mul_le_mul_of_nonneg_left
        (rpow_le_rpow_of_nonpos hp hb.1 (by norm_num)) (rpow_pos_of_pos hj _).le)
      rw [marked,if_pos (show 0 < D.b j ∧ log (D.b j) ∈ Set.Ioc (s-log s) s from ⟨hj,hl,h⟩)]
      linarith
    have hh' : log (D.b j) ∈ Set.Ioc s t := ⟨h,le_of_not_gt hj'⟩
    have h' := centralPrice hs hb hh hx hmax hn hh'
    rw [show marked D s t (deviation D) j = D.b j^r*deviation D j from if_pos (And.intro hj hh')]
    linarith
  have hz : (∫ y in s..t, base D y*rareStep D y j) = 0 := by
    apply Eq.trans (b := ∫ _y in s..t, (0:ℝ)) _ (by simp)
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht]
    intro y hy
    simp only [rareStep,if_neg (show ¬(low y ≤ D.b j ∧ ¬regular D j) from
      fun h => he ⟨y,hy,h⟩),mul_zero]
  linarith

end Few

end
end Manuscript
