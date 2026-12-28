-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveSetup

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def e (A y : ℝ) := (A+100)*δ y
lemma eSmall (h : precise D y A a) : 0 < e A y ∧ e A y ≤ 1/10000 ∧
    0 < δ y ∧ 1 ≤ δ y*X y ∧ Geometry.err y ≤ δ y ∧ 42 ≤ X y := by
  obtain ⟨_,_,hy,ha,hp,hq,hr⟩ := h
  have hy' : 50 ≤ y := le_trans (by norm_num) hy
  have hd : 0 < δ y := rpow_pos_of_pos (by linarith : 0 < y) _
  refine ⟨by unfold e;positivity,hr,hd,by linarith,?_,by unfold X;linarith [add_one_le_exp y]⟩
  have he : margin y ≤ δ y := rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  linarith [(Geometry.facts hy).2.1]

lemma nearXi (h : precise D y A a) (v : Fin 5) (hk : a.u.k ≤ i) (hi : i < a.u.j) :
    |a.ξ (a.nextV v i) i - sumPos D i (a.nextV v i)| ≤ A*δ y*X y := by
  obtain ⟨ht,_,hm⟩ := nextMem h.1 v hi
  obtain ⟨_,hl,hu⟩ := (h.1.2 _ hm).2.2 _ (mem_Ico.mpr ⟨hk,ht⟩)
  obtain ⟨_,_,_,ha,hp,hq,_⟩ := h
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left (show P D y ≤ δ y*X y by linarith) ha.le]

lemma smallGap (h : precise D y A a) (hm : i ∈ ({a.u.a,a.u.b,a.u.c} : Finset ℕ)) :
    |sumPos D i (afterCut D i)-rho*D.b i| ≤ 20*δ y*X y := by
  obtain ⟨hx,hu,_,he,_⟩ := pivotCost h hm
  obtain ⟨_,_,hd,_,hr,hx'⟩ := eSmall h
  apply he.trans
  linarith [mul_le_mul hr hu (by linarith) hd.le,mul_pos hd (show 0 < X y by linarith)]

lemma betweenBC (h : precise D y A a) :
    |sumPos D a.u.b a.u.c-1*D.b a.u.b| ≤ 20*δ y*X y := by
  obtain ⟨hx,hu,_⟩ := pivotCost h (i:=a.u.b) (by simp)
  obtain ⟨_,_,hd,_,_,hx'⟩ := eSmall h
  have hh := (h.2.1.2.2.1 (a.u.b,a.u.c) (by simp [Split.intervals])).1
  rw [one_mul]
  apply hh.trans
  have hy' := (Geometry.small h.2.2.1).1
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hy' (by norm_num))
    (by norm_num)) hu (by linarith) (by positivity)

lemma factorEstimate {q : ℝ} (h : precise D y A a) (v : Fin 5)
    (hi : i ∈ subsets a.u v) (hq : 0 ≤ q) (hq' : q ≤ 3)
    (hs : |sumPos D i (a.nextV v i)-q*D.b i| ≤ 20*δ y*X y) :
    |a.factor D v i - (-q)| ≤ 7*e A y := by
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp (memPiv h.1 v hi).1
  obtain ⟨hx,_,_⟩ := pivotCost h (subPiv _ _ hi)
  obtain ⟨he,_,hd,ht,_,hu⟩ := eSmall h
  have hp : 0 < D.b i-1 := by linarith
  rw [Five.factor,if_pos hi,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have h₃ := abs_le.mp (nearXi h v h₁.le h₂)
  have h₄ := abs_le.mp hs
  have h₅ := mul_le_mul_of_nonneg_left (show X y ≤ 7*(D.b i-1) by linarith) he.le
  unfold e at h₅ ⊢
  rw [abs_le]
  constructor <;> linarith

end SeqFive

end
end Manuscript
