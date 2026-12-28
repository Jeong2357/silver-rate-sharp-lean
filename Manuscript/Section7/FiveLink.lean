-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveEnd

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma sameNext (v : Fin 5) (hi : i+1 < a.u.j) (hm : i+1 ∉ subsets a.u v) :
    a.nextV v i = a.nextV v (i+1) := by
  have he : (insert a.u.j (subsets a.u v)).filter (i < ·) =
      (insert a.u.j (subsets a.u v)).filter (i+1 < ·) := by
    ext u
    simp only [mem_filter,mem_insert]
    by_cases hu : u = i+1
    · subst u; simp [hi.ne,hm]
    rw [show i < u ↔ i+1 < u by omega]
  rw [Five.nextV,Five.nextV,nxt,nxt,he]

lemma nextStep (v : Fin 5) (hi : i+1 ≤ a.u.j) (hm : i+1 ∈ insert a.u.j (subsets a.u v)) :
    a.nextV v i = i+1 :=
  le_antisymm (nxtLe hm (Nat.lt_succ_self _)) (nxtGt _ (by omega))

lemma link (h : a.valid D y A) (v : Fin 5) (hi : i+1 < a.u.j) :
    a.G D (a.phase i) v = a.factor D v (i+1)*a.G D (a.phase (i+1)) v := by
  obtain ⟨_,_,_,hb,hc,_,_⟩ := h.1.1
  by_cases ha' : i+1 = a.u.a
  · rw [Five.phase,if_pos (by omega),ha',Five.phase,if_neg (by omega),if_pos hb]; rfl
  by_cases hb' : i+1 = a.u.b
  · rw [Five.phase,if_neg (by omega),if_pos (by omega),hb',Five.phase,if_neg (by omega),
      if_neg (by omega),if_pos hc]; rfl
  by_cases hc' : i+1 = a.u.c
  · rw [Five.phase,if_neg (by omega),if_neg (by omega),if_pos (by omega),hc',Five.phase,
      if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    change _ = _ * 1
    rw [mul_one];rfl
  have hm : i+1 ∉ subsets a.u v := by
    intro hm
    have hh := subPiv _ _ hm
    simp [ha',hb',hc'] at hh
  have hp : a.phase i = a.phase (i+1) := by unfold Five.phase;split_ifs <;> omega
  rw [Five.factor,if_neg hm,one_mul,hp]

lemma linkCut (hy : 32 ≤ y) (h : a.valid D y A) (v : Fin 5)
    (hm : i+1 ∈ subsets a.u v) :
    (1-D.b (i+1))*a.G D (a.phase i) v =
      a.ξ (a.nextV v (i+1)) (i+1)*a.G D (a.phase (i+1)) v := by
  have ht := big hy h v hm
  have hn := (mem_Ioo.mp (memPiv h v hm).1).2
  rw [link h v hn,Five.factor,if_pos hm]
  field_simp [ne_of_gt (sub_pos.mpr ht)]
  <;> ring

end SeqFive

end
end Manuscript
