-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.CentralScale

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma subPiv (u : Split) (v : Fin 5) :
    subsets u v ⊆ ({u.a,u.b,u.c} : Finset ℕ) := by
  fin_cases v <;> simp [subsets]

lemma memPiv (h : a.valid D y A) (v : Fin 5) (hi : i ∈ subsets a.u v) :
    i ∈ Ioo a.u.k a.u.j ∧ X y/rho^2 < D.b i := by
  have he := subPiv _ _ hi
  rw [← h.1.1.2.2.2.2.2.2.2] at he
  exact mem_filter.mp he

lemma nextMem (h : a.valid D y A) (v : Fin 5) (hi : i < a.u.j) :
    i < a.nextV v i ∧ a.nextV v i ≤ a.u.j ∧
    a.nextV v i ∈ ({a.u.a,a.u.b,a.u.c,a.u.j} : Finset ℕ) := by
  let T := insert a.u.j (subsets a.u v)
  have hs : ∀ j ∈ T, j ≤ a.u.j := by
    intro j hj
    rcases mem_insert.mp hj with rfl|he
    · exact le_rfl
    exact (mem_Ioo.mp (memPiv h v he).1).2.le
  have hn : a.nextV v i ∈ T := nxtMem hs (mem_insert_self _ _) hi
  refine ⟨nxtGt T hi.le,hs _ hn,?_⟩
  rcases mem_insert.mp hn with he|he
  · simp [he]
  have hh := subPiv _ _ he
  simp at hh ⊢
  tauto

lemma xiPos (h : a.valid D y A) (v : Fin 5) (hk : a.u.k ≤ i) (hi : i < a.u.j) :
    0 < a.ξ (a.nextV v i) i := by
  obtain ⟨ht,_,hm⟩ := nextMem h v hi
  exact ((h.2 _ hm).2.2 i (mem_Ico.mpr ⟨hk,ht⟩)).1

lemma big (hy : 32 ≤ y) (h : a.valid D y A) (v : Fin 5) (hi : i ∈ subsets a.u v) :
    1 < D.b i := by
  have ht := (memPiv h v hi).2
  have hr : 0 < rho := by linarith [rho_gt_two]
  rw [div_lt_iff₀ (by positivity)] at ht
  have hx : 33 ≤ X y := by unfold X; linarith [add_one_le_exp y]
  have hu : rho^2 ≤ 6 := by nlinarith [rho_sq]
  by_contra! hn
  nlinarith [mul_le_mul_of_nonneg_right hn (sq_nonneg rho)]

lemma factorNeg (hy : 32 ≤ y) (h : a.valid D y A) (v : Fin 5) (hi : i ∈ subsets a.u v) :
    a.factor D v i < 0 := by
  have hf := big hy h v hi
  obtain ⟨hl,hr⟩ := mem_Ioo.mp (memPiv h v hi).1
  rw [Five.factor,if_pos hi]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (xiPos h v hl.le hr)) (sub_pos.mpr hf)

lemma initialSign (hy : 32 ≤ y) (h : a.valid D y A) (v : Fin 5) :
    0 < signs v * a.init D y v := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h.1.1
  have hk := ((ha.trans hb).trans hc).trans hj
  have hx := xiPos h v le_rfl hk
  have he : a.init D y v = a.ξ (a.nextV v a.u.k) a.u.k *
      (a.factor D v a.u.a*(a.factor D v a.u.b*a.factor D v a.u.c)) := by
    rw [Five.init,Five.x,if_neg hk.ne,Five.phase,if_pos ha]
    rfl
  rw [he]
  have hf (i : ℕ) : (i ∈ subsets a.u v ∧ a.factor D v i < 0) ∨
      (i ∉ subsets a.u v ∧ a.factor D v i = 1) := by
    by_cases hi : i ∈ subsets a.u v
    · exact Or.inl ⟨hi,factorNeg hy h v hi⟩
    exact Or.inr ⟨hi,by rw [Five.factor,if_neg hi]⟩
  have h₁ := hf a.u.a
  have h₂ := hf a.u.b
  have h₃ := hf a.u.c
  fin_cases v <;> simp [subsets,signs,hb.ne,hc.ne,(hb.trans hc).ne,
    hb.ne',hc.ne',(hb.trans hc).ne'] at h₁ h₂ h₃ hx ⊢ <;>
    (try simp [h₁,h₂,h₃])
  · exact hx
  · exact mul_neg_of_pos_of_neg hx h₂
  · exact mul_pos hx (mul_pos_of_neg_of_neg h₁ h₂)
  · exact mul_pos hx (mul_pos_of_neg_of_neg h₂ h₃)
  · exact mul_neg_of_pos_of_neg hx (mul_neg_of_neg_of_pos h₁ (mul_pos_of_neg_of_neg h₂ h₃))

end SeqFive

end
end Manuscript
