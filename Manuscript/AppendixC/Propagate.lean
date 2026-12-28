-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.LastPair

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma lastTiny {z : Row} (h : fine D y A a) (hz : ∀ v, |z v| ≤ 14*e A y*X y) :
    |lastPair a D y z| ≤ 200*e A y := by
  have he := (eSmall h.1).1
  have hx : 0 < X y := exp_pos _
  have hn := normPos h
  have hu : X y*norm4 a D y ≤ 13 := by
    linarith [(lastNorm h).2,mul_le_mul_of_nonneg_right (sizeS h).1 hn.le]
  apply le_trans (b:=14*e A y*X y*norm4 a D y)
  · rw [lastPair,weighted,norm4,weighted,mul_sum]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro v _
    have hp := div_nonneg (betaPos v).le (abs_nonneg (a.init D y v))
    rw [show a.G D 3 v = 1 by rfl,mul_one,mul_one,mul_one,abs_mul,abs_of_nonneg hp,mul_comm (14*_ * _)]
    exact mul_le_mul_of_nonneg_left (hz v) hp
  linarith [mul_le_mul_of_nonneg_left hu he.le]

lemma propagate (h : fine D y A a) {w u : ℕ} {l : Fin 3}
    (hs : span a w u l) :
    lastPair a D y (a.x D y w)-200*e A y ≤ lastPair a D y (a.x D y u) := by
  have ht := lastTiny (z:=a.x D y u-a.x D y w+posSpan D w u • a.G D l.castSucc) h
    (spanEstimate h hs)
  rw [linear,lastSub] at ht
  have hp : 0 ≤ posSpan D w u := sum_nonneg (fun _ _ => le_max_right _ _)
  linarith [(abs_le.mp ht).1,mul_nonpos_of_nonneg_of_nonpos hp (gammaNegative h l)]

lemma zFloor (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.c) :
    -(620*e A y) ≤ lastPair a D y (a.z D y i) := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h.1.1.1.1
  obtain ⟨hk,hc'⟩ := mem_Ico.mp hi
  have hp := (eSmall h.1).1
  have h₀ : lastPair a D y (a.x D y a.u.k) = 0 := by
    change weighted (a.init D y) (a.init D y) (a.G D 3) = 0
    rw [initProd (le_trans (by norm_num : (32:ℝ) ≤ 1000^50) h.1.2.2.1) h.1.1]
    exact signCancellation _ rfl rfl rfl
  have start (w : ℕ) (hw : a.u.k ≤ w) (hu : w ≤ a.u.a) :
      -(200*e A y) ≤ lastPair a D y (a.x D y w) := by
    rcases hw.eq_or_lt with rfl|ht
    · linarith
    have hs : span a a.u.k w 0 :=
      ⟨le_rfl,ht,by omega,fun m hm => by
        have := mem_Ico.mp hm
        rw [Five.phase,if_pos (by omega)];rfl⟩
    linarith [propagate h hs]
  have mid (w : ℕ) (hw : a.u.a ≤ w) (hu : w ≤ a.u.b) :
      -(400*e A y) ≤ lastPair a D y (a.x D y w) := by
    have hs := start a.u.a ha.le le_rfl
    rcases hw.eq_or_lt with rfl|ht
    · linarith
    have hs' : span a a.u.a w 1 :=
      ⟨ha.le,ht,by omega,fun m hm => by
        have := mem_Ico.mp hm
        rw [Five.phase,if_neg (by omega),if_pos (by omega)];rfl⟩
    linarith [propagate h hs']
  have hn : -(600*e A y) ≤ lastPair a D y (a.x D y i) := by
    rcases le_or_gt i a.u.a with hl|hl
    · linarith [start i hk hl]
    rcases le_or_gt i a.u.b with hu|hu
    · linarith [mid i hl.le hu]
    have hs : span a a.u.b i 2 :=
      ⟨by omega,hu,by omega,fun m hm => by
        have := mem_Ico.mp hm
        rw [Five.phase,if_neg (by omega),if_neg (by omega),if_pos (by omega)];rfl⟩
    linarith [mid a.u.b hb.le le_rfl,propagate h hs]
  have hq : norm4 a D y ≤ 13*e A y := by
    have hl := normPos h
    have hx := (eSmall h.1).2.2.2.1
    have hh : 1 ≤ e A y*X y := by
      unfold e;linarith [mul_pos h.1.2.2.2.1 (by linarith : 0 < δ y*X y)]
    have ht : X y*norm4 a D y ≤ 13 := by
      linarith [(lastNorm h).2,mul_le_mul_of_nonneg_right (sizeS h).1 hl.le]
    linarith [mul_le_mul_of_nonneg_left ht hp.le,mul_le_mul_of_nonneg_right hh hl.le]
  rw [Five.z,lastSub]
  linarith [(gradBounds h hi).2]

end SeqFive

end
end Manuscript
