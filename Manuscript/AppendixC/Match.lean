-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.MatchScale

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma matching {B M t C : ℝ} (hd : D.std B M) (ht : star t D.H) (hy : y ≤ t)
    (h : fine D y A a) (hc : 1 ≤ C) (hl : (124000*C*(A+100))^100 ≤ y)
    {u : ℕ} {b : Block} (ho : b.ok D a.u.j u) (hen : entry D y C a.u.j u b) :
    fits a.u.k a.u.j u (a.block D y) b := by
  intro i hi w hw
  let T := a.block D y
  obtain ⟨hp,hr,_⟩ := endPos hd ht hy h
  have hn := normPos h
  obtain ⟨⟨hg,hg'⟩,⟨hz,hz'⟩⟩ := hen _ hw
  obtain ⟨_,hq,hq',_⟩ := ho.2.2.2.2 _ hw
  have eg : ⟪T.g i,T.x a.u.j⟫_ℝ = -a.hbar D y*lastPair a D y (a.g D y i) :=
    endDot a D y _
  have ez : ⟪T.z i,T.x a.u.j⟫_ℝ = -a.hbar D y*lastPair a D y (a.z D y i) :=
    endDot a D y _
  have hb : 0 ≤ ‖b.x a.u.j‖^2 := sq_nonneg _
  rcases lt_or_ge i a.u.c with he|he
  · have hm := mem_Ico.mpr ⟨(mem_Ico.mp hi).1,he⟩
    obtain ⟨l,hs⟩ := beforeLast h.1.1 hm
    obtain ⟨ha,ha'⟩ := activeEq h hm l hs
    have hd' : T.dual i = P D y*norm4 a D y := by
      change ⟪embed (a.init D y) (a.g D y i),embed (a.init D y) (a.z D y i)⟫_ℝ -
        a.phi D y (a.z D y i) = penalty a D y
      rw [embedDot,ha,score];ring
    constructor
    · apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) hq')
      have h₁ : ⟪T.z i,T.x a.u.j⟫_ℝ ≤ 620*e A y*a.hbar D y := by
        rw [ez]
        linarith only [mul_le_mul_of_nonneg_left (zFloor h hm) hp.le]
      apply (mul_le_mul h₁ hg' hg (by have := (eSmall h.1).1;positivity)).trans
      have hx : 0 < X y := exp_pos _
      rw [← mul_div_assoc,div_le_iff₀ hx]
      change 1/200 ≤ (a.block D y).q i at ha'
      linarith only [mul_le_mul_of_nonneg_right (smallZ hd ht hy h hc hl) hb,
        mul_le_mul_of_nonneg_left ha' (mul_nonneg hb hx.le)]
    have h₁ : ⟪T.g i,T.x a.u.j⟫_ℝ ≤ a.hbar D y*norm4 a D y/4 := by
      rw [eg]
      linarith only [mul_le_mul_of_nonneg_left (gradBounds h hm).1 hp.le]
    apply (mul_le_mul h₁ hz' hz (by positivity)).trans
    rw [normEndEq,hd']
    have h₂ := mul_le_mul_of_nonneg_right hr
      (show 0 ≤ a.hbar D y*norm4 a D y*b.q w by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (hScale hd ht hy h).1 (mul_nonneg hn.le hb)
    linarith only [h₂,h₃,mul_nonneg (show 0 ≤ P D y by linarith [h.1.2.2.2.2.1]) (mul_nonneg hn.le hb)]
  obtain ⟨r,hr,v,hv,hg₁,hz₁,_⟩ := lastShapes h (mem_Ico.mpr ⟨he,(mem_Ico.mp hi).2⟩)
  obtain ⟨_,hQ,hQ',_⟩ := (formsBlock h hp).2.2.2.2 _ hi
  have h₁ : ⟪T.z i,T.x a.u.j⟫_ℝ ≤ 0 := by
    rw [ez,hz₁,lastPair,rowMul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (mul_nonneg hv hn.le)
  have h₂ : ⟪T.g i,T.x a.u.j⟫_ℝ ≤ 0 := by
    rw [eg,hg₁,lastPair,rowMul]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (mul_nonneg hr.1 hn.le)
  exact ⟨(mul_nonpos_of_nonpos_of_nonneg h₁ hg).trans
    (add_nonneg (mul_nonneg hb hQ) (mul_nonneg (sq_nonneg _) hq')),
    (mul_nonpos_of_nonpos_of_nonneg h₂ hz).trans
    (add_nonneg (mul_nonneg hb hQ') (mul_nonneg (sq_nonneg _) hq))⟩

theorem compatibility : CompatibilityClaim := by
  intro A ha C hc B hb
  obtain ⟨s,hs,M,hm,h⟩ := finer ha B hb
  refine ⟨max s ((124000*C*(A+100))^100),hs.trans (le_max_left _ _),M,hm,?_⟩
  intro D hd t ht y hy a hv u b ho hen
  obtain ⟨hy',hl⟩ := max_le_iff.mp hy.1
  exact matching hd ht hy.2 (h D hd t ht y ⟨hy',hy.2⟩ a hv) hc hl ho hen

end SeqFive

end
end Manuscript
