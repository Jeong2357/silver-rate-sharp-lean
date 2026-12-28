-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Slack

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma alternatives (G : Fin 4 → Row) (d : Fin 7) (v : Fin 5)
    (hn : d = 3 → v ≠ 2 ∧ v ≠ 4) :
    dirs G d v = 0 ∨ ∃ m : Fin 4, dirs G d v = G m v ∧ (m = 0 → v ≠ 2 ∧ v ≠ 4) := by
  fin_cases d
  · exact Or.inr ⟨3,rfl,fun h => by contradiction⟩
  · exact Or.inr ⟨2,rfl,fun h => by contradiction⟩
  · exact Or.inr ⟨1,rfl,fun h => by contradiction⟩
  · exact Or.inr ⟨0,rfl,fun _ => hn rfl⟩
  · change mask 2 v*G 2 v = 0 ∨ ∃ m : Fin 4, mask 2 v*G 2 v = G m v ∧ _
    fin_cases v <;> first | (left;simp [mask]; done) | (right;exact ⟨2,by simp [mask],by decide⟩)
  · change mask 1 v*G 1 v = 0 ∨ ∃ m : Fin 4, mask 1 v*G 1 v = G m v ∧ _
    fin_cases v <;> first | (left;simp [mask]; done) | (right;exact ⟨1,by simp [mask],by decide⟩)
  change mask 0 v*G 0 v = 0 ∨ ∃ m : Fin 4, mask 0 v*G 0 v = G m v ∧ _
  fin_cases v <;> first | (left;simp [mask]; done) | (right;exact ⟨0,by simp [mask],by decide⟩)

lemma componentOrder (h : fine D y A a) (l : Fin 3) (d : Fin 7) (v : Fin 5)
    (hn : ¬(l = 2 ∧ d = 3)) :
    0 ≤ (a.G D l.castSucc v - dirs (a.G D) d v)*a.G D l.castSucc v := by
  by_cases hd : d = 3
  · subst d
    exact nonnegative h l 0 v (fun he => hn ⟨he.1,rfl⟩)
  rcases alternatives (a.G D) d v (fun hh => (hd hh).elim) with he|⟨m,he,hm⟩
  · rw [he,sub_zero]; exact mul_self_nonneg _
  rw [he]
  exact nonnegative h l m v (by rintro ⟨_,hm',hv⟩; have := hm hm'; tauto)

lemma exceptionalOrder (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j)
    (hl : a.phase i = 2) :
    0 ≤ ∑ v, beta v/|a.init D y v| * (a.G D 2 v-a.G D 0 v)*a.z D y i v := by
  have hs : 0 < sumPos D a.u.k a.u.j := by linarith [(center h.1).1,exp_pos y,show X y = exp y from rfl]
  apply nonneg_of_mul_nonneg_right _ hs
  rw [mul_sum]
  have he (v : Fin 5) : sumPos D a.u.k a.u.j *
      (beta v/|a.init D y v| * (a.G D 2 v-a.G D 0 v)*a.z D y i v) =
      beta v * chargeGap a D y v * slack a D y i v := by
    rw [zEq (mem_Ico.mp hi).2,hl,chargeGap,scale];ring
  simp_rw [he]
  have h₀ : chargeGap a D y 0 = 0 := by simp [chargeGap,gZero]
  have hh := equalSlack (stage2 h.1.1 hl) D y
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ]
  change 0 ≤ 1*chargeGap a D y 0*slack a D y i 0+
    (2*chargeGap a D y 1*slack a D y i 1+(1*chargeGap a D y 2*slack a D y i 2+
    (1*chargeGap a D y 3*slack a D y i 3+(1*chargeGap a D y 4*slack a D y i 4+0))))
  rw [h₀,hh.1,hh.2]
  linarith only [mul_nonneg (pairPositive h).1 (bounds h.1 hi 2).1,
    mul_nonneg (pairPositive h).2 (bounds h.1 hi 4).1]

lemma maximizes (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j)
    (l : Fin 3) (hl : a.phase i = l.castSucc) (d : Fin 7) :
    weighted (a.init D y) (dirs (a.G D) d) (a.z D y i) ≤
      weighted (a.init D y) (a.G D l.castSucc) (a.z D y i) := by
  rw [← sub_nonneg,weighted,weighted,← sum_sub_distrib]
  simp_rw [← sub_mul,← mul_sub]
  by_cases hn : l = 2 ∧ d = 3
  · rcases hn with ⟨rfl,rfl⟩
    exact exceptionalOrder h hi hl
  apply sum_nonneg
  intro v _
  rw [zEq (mem_Ico.mp hi).2,hl]
  have ht := mul_nonneg (componentOrder h l d v hn) (bounds h.1 hi v).1
  have hp := div_nonneg (betaPos v).le (abs_nonneg (a.init D y v))
  linarith only [mul_nonneg hp ht]

end SeqFive

end
end Manuscript
