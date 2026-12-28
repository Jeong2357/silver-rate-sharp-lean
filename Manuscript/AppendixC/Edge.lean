-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.FirstNorm

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma signedG (h : fine D y A a) (i : ℕ) :
    let b := a.block D y
    ⟪b.g i,b.x a.u.k⟫_ℝ = signed (a.g D y i) := by
  change ⟪embed (a.init D y) (a.g D y i),embed (a.init D y) (a.init D y)⟫_ℝ = _
  rw [real_inner_comm,embedDot,initProd (le_trans (by norm_num : (32:ℝ) ≤ 1000^50)
    h.1.2.2.1) h.1.1];rfl

lemma signedZ (h : fine D y A a) (i : ℕ) :
    let b := a.block D y
    ⟪b.z i,b.x a.u.k⟫_ℝ = signed (a.z D y i) := by
  change ⟪embed (a.init D y) (a.z D y i),embed (a.init D y) (a.init D y)⟫_ℝ = _
  rw [real_inner_comm,embedDot,initProd (le_trans (by norm_num : (32:ℝ) ≤ 1000^50)
    h.1.2.2.1) h.1.1];rfl

lemma chargeEdge (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j) (hk : 0 < a.u.k) :
    signed (a.z D y i) ≤ 3*D.b a.u.k*a.phi D y (a.z D y i) := by
  obtain ⟨hx,hs⟩ := rightSize h.1.1.1 h.1.2.2.1 hk
  have hp := (show 0 < X y from exp_pos _).trans hx
  rcases lt_or_ge i a.u.b with hl|hl
  · have hc := h.1.1.1.1.2.2.2.2.1
    have ht := mem_Ico.mpr ⟨(mem_Ico.mp hi).1,hl.trans hc⟩
    obtain ⟨l,he⟩ := beforeLast h.1.1 ht
    obtain ⟨he',hq⟩ := activeEq h ht l he
    unfold score at he'
    have hm : weighted (a.init D y) (a.g D y i) (a.z D y i) ≤
        101/100*a.phi D y (a.z D y i) := by linarith [(penaltyBounds h).2]
    have hu := mul_le_mul hs hm (by linarith [(penaltyBounds h).1])
      (by positivity)
    linarith only [hu,zSum h hi hl,
      mul_nonneg hp.le (show 0 ≤ a.phi D y (a.z D y i) from le_max_left _ _)]
  rw [lateZero h.1.1 hl (Or.inr rfl)]
  exact mul_nonneg (by positivity) (le_max_left _ _)

lemma edgeBounds (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j) :
    let b := a.block D y
    ⟪b.g i,b.x a.u.k⟫_ℝ ∈ Set.Icc 0 (100*‖b.x a.u.k‖^2/X y) ∧
    ⟪b.z i,b.x a.u.k⟫_ℝ ∈ Set.Icc 0 (100*‖b.x a.u.k‖^2) ∧
    (0 < a.u.k → ⟪b.z i,b.x a.u.k⟫_ℝ ≤ 3*D.b a.u.k*b.q i) := by
  let b := a.block D y
  obtain ⟨hg,hz⟩ := normPair h hi
  have hb := norm_nonneg (b.x a.u.k)
  have hx : 0 < X y := exp_pos _
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · exact (firstSign h hi (Or.inl rfl)).trans_eq (signedG h i).symm
  · apply (real_inner_le_norm (b.g i) (b.x a.u.k)).trans
    rw [le_div_iff₀ hx]
    linarith only [mul_le_mul_of_nonneg_right hg hb]
  · exact (firstSign h hi (Or.inr rfl)).trans_eq (signedZ h i).symm
  · apply (real_inner_le_norm (b.z i) (b.x a.u.k)).trans
    linarith only [mul_le_mul_of_nonneg_right hz hb]
  intro hk
  exact (signedZ h i).trans_le (chargeEdge h hi hk)

theorem edges : EdgeBounds := by
  intro A ha
  refine ⟨100,by norm_num,?_⟩
  intro B hb
  obtain ⟨s,hs,M,hm,h⟩ := finer ha B hb
  refine ⟨s,hs,M,hm,?_⟩
  intro D hd t ht y hy a hv _b _k i hi
  exact edgeBounds (h D hd t ht y hy a hv) hi

end SeqFive

end
end Manuscript
