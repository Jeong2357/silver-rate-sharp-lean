-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.After

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma beforeLast (h : a.valid D y A) (hi : i ∈ Ico a.u.k a.u.c) :
    ∃ l : Fin 3, a.phase i = l.castSucc := by
  have hi' := (mem_Ico.mp hi).2
  unfold Five.phase
  split
  · exact ⟨0,rfl⟩
  split
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

lemma endPos {B M t : ℝ} (hd : D.std B M) (ht : star t D.H)
    (hy : y ≤ t) (h : fine D y A a) :
    0 < a.hbar D y ∧ 3*D.b a.u.j ≤ 4*a.hbar D y ∧ a.hbar D y ≤ D.b a.u.j := by
  have hl := h.1.2.2.1
  have he := abs_le.mp (endError hd ht hl hy h.1.1)
  have hp : 2 ≤ y := le_trans (by norm_num) hl
  have hx := (mem_filter.mp h.1.1.1.1.2.1).2
  have hj := (show 0 < X y from exp_pos _).trans hx
  have hu : y^(-8:ℤ) ≤ 1/8 := by
    rw [zpow_neg]
    norm_num
    exact (inv_anti₀ (by norm_num) ((by norm_num : (8:ℝ) ≤ 2^8).trans
      (pow_le_pow_left₀ (by norm_num) hp 8))).trans (by norm_num)
  have hh := mul_le_mul_of_nonneg_right hu hj.le
  refine ⟨by linarith,by linarith,?_⟩
  have hw := Back.sizeY hd ht hl hy
  have hw' : D.b a.u.j ≤ Y D y := by
    obtain ⟨hk,_,ha,hb,hc,hj',_⟩ := h.1.1.1.1
    apply (le_abs_self _).trans
    apply shortBound h.1.1.1.2.2.1.1.1
    rw [← hk]
    exact mem_Ioc.mpr ⟨by omega,le_rfl⟩
  have h₀ : 0 ≤ 1-D.b a.u.j/D.κ := sub_nonneg.mpr ((div_le_one (by linarith [hd.1])).mpr
    (by linarith [hw.2.1,hw.1]))
  unfold Five.hbar
  linarith [mul_nonneg h₀ (zero_le_one.trans h.1.2.2.2.2.1)]

lemma globalSupport (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j) :
    ∃ r ≥ (0:ℝ), a.phi D y (a.z D y i) = weighted (a.init D y) (a.g D y i) (a.z D y i)-r ∧
      ∀ z, weighted (a.init D y) (a.g D y i) z-r ≤ a.phi D y z := by
  rcases lt_or_ge i a.u.c with hu|hu
  · have ht := mem_Ico.mpr ⟨(mem_Ico.mp hi).1,hu⟩
    obtain ⟨l,hl⟩ := beforeLast h.1.1 ht
    exact ⟨penalty a D y,(penaltyBounds h).1.le,(activeEq h ht l hl).1,activeLe h ht l hl⟩
  exact lastActive h (mem_Ico.mpr ⟨hu,(mem_Ico.mp hi).2⟩)

lemma formsBlock (h : fine D y A a) (hp : 0 < a.hbar D y) :
    (a.block D y).ok D a.u.k a.u.j := by
  obtain ⟨_,hj,ha,hb,hc,hj',_⟩ := h.1.1.1.1
  have hy : 32 ≤ y := le_trans (by norm_num) h.1.2.2.1
  refine ⟨((ha.trans hb).trans hc).trans hj',(mem_Icc.mp (mem_filter.mp hj).1).2,?_,?_,?_⟩
  · intro he
    have hv := normInitial hy h.1.1
    rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hv
    have ht (v : Fin 5) (_ : v ∈ univ) : 0 < beta v* |a.init D y v| :=
      mul_pos (betaPos _) (abs_pos.mpr (right_ne_zero_of_mul (initialSign hy h.1.1 v).ne'))
    exact (sum_pos ht univ_nonempty).ne hv
  · intro he
    have hv := normEnd a D y
    rw [he,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at hv
    have ht (v : Fin 5) (_ : v ∈ univ) : 0 < beta v/|a.init D y v| :=
      div_pos (betaPos _) (abs_pos.mpr (right_ne_zero_of_mul (initialSign hy h.1.1 v).ne'))
    exact (mul_pos (pow_pos hp 2) (sum_pos ht univ_nonempty)).ne hv
  intro i hi
  obtain ⟨r,hr,he,hs⟩ := globalSupport h hi
  have hd : (a.block D y).dual i = r := by
    change ⟪embed (a.init D y) (a.g D y i),embed (a.init D y) (a.z D y i)⟫_ℝ - a.phi D y (a.z D y i) = r
    rw [embedDot,he];ring
  refine ⟨?_,le_max_left _ _,hr.trans hd.ge,update hy h.1.1 hi,?_⟩
  · ext v
    let w := sqrt (beta v/|a.init D y v|)
    change w*a.x D y i v = w*(a.x D y i v-a.g D y i v)+w*a.g D y i v
    ring
  intro u _
  rw [hd]
  change ⟪embed (a.init D y) (a.g D y i),embed (a.init D y) (a.z D y u)⟫_ℝ ≤ r + a.phi D y (a.z D y u)
  rw [embedDot]
  linarith [hs (a.z D y u)]

theorem directions : DirectionBounds := by
  intro A ha
  refine ⟨1/200,by norm_num,?_⟩
  intro B hb
  obtain ⟨s,hs,M,hm,h⟩ := finer ha B hb
  refine ⟨s,hs,M,hm,?_⟩
  intro D hd t ht y hy a hv
  have hf := h D hd t ht y hy a hv
  refine ⟨formsBlock hf (endPos hd ht hy.2 hf).1,?_⟩
  intro i hi
  obtain ⟨l,hl⟩ := beforeLast hv hi
  obtain ⟨he,hl'⟩ := activeEq hf hi l hl
  refine ⟨?_,hl'⟩
  change a.phi D y (a.z D y i) =
    ⟪embed (a.init D y) (a.g D y i),embed (a.init D y) (a.z D y i)⟫_ℝ - penalty a D y
  rw [embedDot];exact he

end SeqFive

end
end Manuscript
