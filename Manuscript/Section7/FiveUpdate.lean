-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveLink

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma component (hy : 32 ≤ y) (h : a.valid D y A) (v : Fin 5) (hi : i ∈ Ico a.u.k a.u.j) :
    a.x D y (i+1) v = (1-D.b (i+1))*a.g D y i v+(1-D.b (i+1)/D.κ)*a.z D y i v := by
  obtain ⟨hk,hj⟩ := mem_Ico.mp hi
  have hi' : i+1 ≤ a.u.j := hj
  rw [Five.z,Pi.sub_apply,Five.x,Five.g,Five.x,if_neg hj.ne]
  by_cases he : i+1 = a.u.j
  · have hn := nextStep (a:=a) (i:=i) v hi' (mem_insert.mpr (Or.inl he))
    have hx := (h.2 _ (show a.u.j ∈ ({a.u.a,a.u.b,a.u.c,a.u.j} : Finset ℕ) by simp)).1
    rw [← he,Nat.add_sub_cancel,if_pos rfl] at hx
    have hu : a.phase i = 3 := by
      obtain ⟨_,_,_,hb,hc,ht,_⟩ := h.1.1
      unfold Five.phase;split_ifs <;> omega
    rw [if_pos he,hn,hx,if_pos he,hu,show a.G D 3 v = 1 by rfl,he,Five.hbar]
    rw [add_sub_cancel_right,max_eq_right zero_le_one,min_self]
    ring
  rw [if_neg he]
  have ht := lt_of_le_of_ne hi' he
  by_cases hm : i+1 ∈ subsets a.u v
  · have hn := nextStep (a:=a) (i:=i) v hi' (mem_insert.mpr (Or.inr hm))
    have hx := (h.2 _ (hn ▸ (nextMem h v hj).2.2 : i+1 ∈
        ({a.u.a,a.u.b,a.u.c,a.u.j} : Finset ℕ))).1
    rw [Nat.add_sub_cancel,if_neg he,add_zero] at hx
    rw [hn,hx,if_neg he,sub_zero,max_eq_right zero_le_one,min_self,one_mul,sub_self,
      mul_zero,add_zero,linkCut hy h v hm]
  have hn := sameNext (a:=a) v ht hm
  have hg := link h v ht
  rw [Five.factor,if_neg hm,one_mul] at hg
  obtain ⟨hn',_,hv⟩ := nextMem h v ht
  have hx := (h.2 _ hv).2.1 (i+1) (mem_Ioo.mpr ⟨by omega,hn'⟩)
  rw [Nat.add_sub_cancel,slope] at hx
  rw [hn,hg,hx]
  ring

theorem update (hy : 32 ≤ y) (h : a.valid D y A) (hi : i ∈ Ico a.u.k a.u.j) :
    let b := a.block D y
    b.x (i+1) = (1-D.b (i+1)) • b.g i + (1-D.b (i+1)/D.κ) • b.z i := by
  ext v
  let f := sqrt (beta v / |a.init D y v|)
  change f*a.x D y (i+1) v = (1-D.b (i+1))*(f*a.g D y i v)+(1-D.b (i+1)/D.κ)*(f*a.z D y i v)
  rw [component hy h v hi]
  ring

end SeqFive

end
end Manuscript
