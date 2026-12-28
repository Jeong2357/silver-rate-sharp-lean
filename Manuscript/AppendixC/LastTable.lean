-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveSize

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma dirDiff (h : precise D y A a) (l : Fin 7) (v : Fin 5) :
    |dirs (a.G D) l v - dirs ideal l v| ≤ 300*e A y ∧ |dirs (a.G D) l v| ≤ 7 := by
  have hm (m : Fin 3) (r : Fin 4) :
      |(mask m * a.G D r) v-(mask m * ideal r) v| ≤ 300*e A y ∧
      |(mask m * a.G D r) v| ≤ 7 := by
    have he : mask m v = 0 ∨ mask m v = 1 := by fin_cases m <;> fin_cases v <;> simp [mask]
    rcases he with he|he
    · have hp := (eSmall h).1
      simp [he,hp.le]
    simpa [he] using And.intro (table h r v) (gLimit h r v)
  fin_cases l
  · exact ⟨table h 3 v,gLimit h 3 v⟩
  · exact ⟨table h 2 v,gLimit h 2 v⟩
  · exact ⟨table h 1 v,gLimit h 1 v⟩
  · exact ⟨table h 0 v,gLimit h 0 v⟩
  · exact hm 2 2
  · exact hm 1 1
  exact hm 0 0

lemma lastDiff (h : precise D y A a) (l : Fin 7) :
    |sumPos D a.u.k a.u.j * weighted (a.init D y) (dirs (a.G D) l) (a.G D 3) -
      expectations l| ≤ 60000*e A y := by
  rw [← idealProducts l,weighted,weighted,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _ : Fin 5, 12000*e A y)
  · apply sum_le_sum
    intro i _
    have hb : |beta i| ≤ 2 := by fin_cases i <;> norm_num [beta]
    obtain ⟨he,hu⟩ := dirDiff h l i
    have hr := mulErr (normRatio h i) he (by norm_num : |(1:ℝ)| ≤ 1) hu
    rw [one_mul] at hr
    rw [show a.G D 3 i = 1 by rfl,show ideal 3 i = 1 by fin_cases i <;> rfl,abs_one,div_one,mul_one,mul_one]
    apply le_trans (b:=|beta i| *
      |sumPos D a.u.k a.u.j/|a.init D y i| * dirs (a.G D) l i - dirs ideal l i|)
    · rw [← abs_mul];exact le_of_eq (by congr 1;ring)
    apply (mul_le_mul hb hr (abs_nonneg _) (by norm_num)).trans
    linarith [(eSmall h).1]
  simp;linarith

end SeqFive

end
end Manuscript
