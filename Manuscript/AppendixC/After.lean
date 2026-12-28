-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Phi

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma rowMul (x z r : Row) (t : ℝ) :
    weighted r (t • x) z = t*weighted r x z := by
  rw [weighted,weighted,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring
lemma colMul (x z r : Row) (t : ℝ) :
    weighted r x (t • z) = t*weighted r x z := by
  rw [weighted,weighted,mul_sum]
  apply sum_congr rfl
  intro v _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

lemma lastShapes (h : fine D y A a) (hi : i ∈ Ico a.u.c a.u.j) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ b ≥ (0:ℝ),
      a.g D y i = t • a.G D 3 ∧ a.z D y i = b • a.G D 3 ∧
      t*(b-P D y)=max 0 (b-P D y) := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h.1.1.1.1
  obtain ⟨hi',hi''⟩ := mem_Ico.mp hi
  have hn (v : Fin 5) : a.nextV v i = a.u.j := by
    have h₁ : a.nextV v i ∈ insert a.u.j (subsets a.u v) := by
      apply nxtMem _ (mem_insert_self _ _) hi''
      intro u hu
      rcases mem_insert.mp hu with rfl|hu
      · exact le_rfl
      exact (mem_Ioo.mp (memPiv h.1.1 v hu).1).2.le
    rcases mem_insert.mp h₁ with he|he
    · exact he
    have ht := subPiv _ _ he
    have hu := (nextMem h.1.1 v hi'').1
    simp at ht;omega
  have hl : a.phase i = 3 := by unfold Five.phase;split_ifs <;> omega
  let t := min 1 (max 0 (a.ξ a.u.j i - P D y))
  have he : cutoff a D y i 0 = t := by rw [cutoff,hn,if_pos rfl]
  obtain ⟨hu,ht⟩ := bounds h.1 (i:=i) (mem_Ico.mpr ⟨by omega,hi''⟩) 0
  unfold slack at hu
  rw [he,hn] at hu
  rw [he] at ht
  refine ⟨t,ht,_,hu,?_,?_,?_⟩
  · ext v; simp [Five.g,hn,hl,t]
  · ext v; rw [zEq hi'',hl,slack,cutoff,hn,if_pos rfl];rfl
  rcases le_total (a.ξ a.u.j i-P D y) 0 with h₁|h₁
  · rw [show t=0 by simp [t,max_eq_left h₁],zero_mul,sub_zero,max_eq_left h₁]
  rcases le_total (a.ξ a.u.j i-P D y) 1 with h₂|h₂
  · rw [show t = a.ξ a.u.j i-P D y by simp [t,max_eq_right h₁,min_eq_right h₂],
        show a.ξ a.u.j i-(a.ξ a.u.j i-P D y)-P D y = 0 by ring]
    simp
  rw [show t=1 by simp [t,max_eq_right h₁,min_eq_left h₂],one_mul,max_eq_right (by linarith)]

lemma lastMax (h : fine D y A a) (l : Fin 7) :
    weighted (a.init D y) (dirs (a.G D) l) (a.G D 3) ≤ norm4 a D y := by
  by_cases hl : l = 0
  · subst l; exact le_rfl
  have hv : expectations l ≤ 4 := by
    have hs := sqrt_nonneg 2
    fin_cases l <;> first | contradiction | (simp [expectations]<;> linarith)
  apply le_of_mul_le_mul_left _ (posS h)
  linarith [(abs_le.mp (lastClose h l)).2,(lastNorm h).1]

lemma lastActive (h : fine D y A a) (hi : i ∈ Ico a.u.c a.u.j) :
    ∃ r ≥ (0:ℝ), a.phi D y (a.z D y i) = weighted (a.init D y) (a.g D y i) (a.z D y i)-r ∧
      ∀ z, weighted (a.init D y) (a.g D y i) z-r ≤ a.phi D y z := by
  obtain ⟨t,ht,b,hb,hg,hz,he⟩ := lastShapes h hi
  have hp := (penaltyBounds h).1
  have hn := normPos h
  have aux (z : Row) : weighted (a.init D y) (a.g D y i) z-t*penalty a D y ≤ a.phi D y z := by
    have h₁ := gammaLe a D y 3 z
    unfold score at h₁
    have h₂ : 0 ≤ a.phi D y z := le_max_left _ _
    rw [hg,rowMul]
    linarith only [mul_le_mul_of_nonneg_left h₁ ht.1,
      mul_nonneg (sub_nonneg.mpr ht.2) h₂]
  refine ⟨t*penalty a D y,mul_nonneg ht.1 hp.le,le_antisymm ?_ (aux _),aux⟩
  rw [hg,hz,rowMul,colMul]
  change _ ≤ t*(b*norm4 a D y)-t*(P D y*norm4 a D y)
  rw [show t*(b*norm4 a D y)-t*(P D y*norm4 a D y)=t*(b-P D y)*norm4 a D y by ring,he]
  apply phiUpper (mul_nonneg (le_max_left _ _) hn.le)
  intro d
  rw [score,colMul,penalty]
  linarith only [mul_le_mul_of_nonneg_left (lastMax h d) hb,
    mul_le_mul_of_nonneg_right (le_max_right 0 (b-P D y)) hn.le]

end SeqFive

end
end Manuscript
