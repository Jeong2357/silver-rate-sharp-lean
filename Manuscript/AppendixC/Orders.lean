-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Fine

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma tieA (h : a.valid D y A) (v : Fin 5) (hv : v = 1 ∨ v = 3) :
    a.G D 0 v = a.G D 1 v := by
  obtain ⟨_,_,_,hb,hc,_,_⟩ := h.1.1
  apply equalFactor h 0 v
  rcases hv with rfl|rfl <;> simp [point,subsets,hb.ne,(hb.trans hc).ne]
lemma tieC (h : a.valid D y A) (v : Fin 5) (hv : v = 1 ∨ v = 2) :
    a.G D 2 v = a.G D 3 v := by
  obtain ⟨_,_,_,hb,hc,_,_⟩ := h.1.1
  apply equalFactor h 2 v
  rcases hv with rfl|rfl <;> simp [point,subsets,hc.ne',(hb.trans hc).ne']

lemma orderGap (h : fine D y A a) (l d : Fin 4) (v : Fin 5)
    (hp : 0 < ideal l v) (hd : ideal d v + 1 ≤ ideal l v) :
    0 ≤ (a.G D l v - a.G D d v)*a.G D l v := by
  have he : 1 ≤ ideal l v := by
    have hx := rho_gt_two
    fin_cases l <;> fin_cases v <;> simp [ideal] at hp ⊢ <;> nlinarith [rho_sq,le_abs_self rho]
  have h₁ := abs_le.mp (closeG h l v)
  have h₂ := abs_le.mp (closeG h d v)
  exact mul_nonneg (by linarith) (by linarith)
lemma orderNeg (h : fine D y A a) (l d : Fin 4) (v : Fin 5)
    (hp : ideal l v ≤ -1) (hd : ideal l v + 1 ≤ ideal d v) :
    0 ≤ (a.G D l v - a.G D d v)*a.G D l v := by
  have h₁ := abs_le.mp (closeG h l v)
  have h₂ := abs_le.mp (closeG h d v)
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma nonnegative (h : fine D y A a) (l : Fin 3) (d : Fin 4) (v : Fin 5)
    (hn : ¬(l = 2 ∧ d = 0 ∧ (v = 2 ∨ v = 4))) :
    0 ≤ (a.G D l.castSucc v - a.G D d v)*a.G D l.castSucc v := by
  have hr := rho_gt_two
  have hs := rho_sq
  fin_cases l <;> fin_cases d <;> fin_cases v
  · change 0 ≤ (a.G D 0 0 - a.G D 0 0)*_ ; simp
  · change 0 ≤ (a.G D 0 1 - a.G D 0 1)*_ ; simp
  · change 0 ≤ (a.G D 0 2 - a.G D 0 2)*_ ; simp
  · change 0 ≤ (a.G D 0 3 - a.G D 0 3)*_ ; simp
  · change 0 ≤ (a.G D 0 4 - a.G D 0 4)*_ ; simp
  · simp [gZero]
  · change 0 ≤ (a.G D 0 1 - a.G D 1 1)*a.G D 0 1
    rw [tieA h.1.1 1 (by decide),sub_self,zero_mul]
  · apply orderGap h 0 1 2 <;> simp [ideal] <;> linarith
  · change 0 ≤ (a.G D 0 3 - a.G D 1 3)*a.G D 0 3
    rw [tieA h.1.1 3 (by decide),sub_self,zero_mul]
  · apply orderNeg h 0 1 4 <;> simp [ideal] <;> linarith [le_abs_self rho]
  · simp [gZero]
  · apply orderNeg h 0 2 1 <;> simp [ideal] <;> linarith
  · apply orderGap h 0 2 2 <;> simp [ideal] <;> linarith
  · apply orderGap h 0 2 3 <;> simp [ideal] <;> linarith
  · apply orderNeg h 0 2 4 <;> simp [ideal] <;> linarith [le_abs_self rho]
  · simp [gZero]
  · apply orderNeg h 0 3 1 <;> simp [ideal] <;> linarith
  · apply orderGap h 0 3 2 <;> simp [ideal] <;> linarith
  · apply orderGap h 0 3 3 <;> simp [ideal] <;> linarith
  · apply orderNeg h 0 3 4 <;> simp [ideal] <;> linarith [le_abs_self rho]
  · simp [gZero]
  · change 0 ≤ (a.G D 1 1 - a.G D 0 1)*a.G D 1 1
    rw [tieA h.1.1 1 (by decide),sub_self,zero_mul]
  · apply orderNeg h 1 0 2 <;> simp [ideal] <;> linarith
  · change 0 ≤ (a.G D 1 3 - a.G D 0 3)*a.G D 1 3
    rw [tieA h.1.1 3 (by decide),sub_self,zero_mul]
  · apply orderGap h 1 0 4 <;> simp [ideal] <;> linarith
  · change 0 ≤ (a.G D 1 0 - a.G D 1 0)*_ ; simp
  · change 0 ≤ (a.G D 1 1 - a.G D 1 1)*_ ; simp
  · change 0 ≤ (a.G D 1 2 - a.G D 1 2)*_ ; simp
  · change 0 ≤ (a.G D 1 3 - a.G D 1 3)*_ ; simp
  · change 0 ≤ (a.G D 1 4 - a.G D 1 4)*_ ; simp
  · simp [gZero]
  · apply orderNeg h 1 2 1 <;> simp [ideal] <;> linarith
  · apply orderNeg h 1 2 2 <;> simp [ideal] <;> linarith
  · apply orderGap h 1 2 3 <;> simp [ideal] <;> linarith
  · apply orderGap h 1 2 4 <;> simp [ideal] <;> linarith
  · simp [gZero]
  · apply orderNeg h 1 3 1 <;> simp [ideal] <;> linarith
  · apply orderNeg h 1 3 2 <;> simp [ideal] <;> linarith
  · apply orderGap h 1 3 3 <;> simp [ideal] <;> linarith
  · apply orderGap h 1 3 4 <;> simp [ideal] <;> linarith
  · simp [gZero]
  · apply orderGap h 2 0 1 <;> simp [ideal] <;> linarith
  · exact (hn (by decide)).elim
  · apply orderNeg h 2 0 3 <;> simp [ideal] <;> linarith
  · exact (hn (by decide)).elim
  · simp [gZero]
  · apply orderGap h 2 1 1 <;> simp [ideal] <;> linarith
  · apply orderGap h 2 1 2 <;> simp [ideal] <;> linarith
  · apply orderNeg h 2 1 3 <;> simp [ideal] <;> linarith
  · apply orderNeg h 2 1 4 <;> simp [ideal] <;> linarith
  · change 0 ≤ (a.G D 2 0 - a.G D 2 0)*_ ; simp
  · change 0 ≤ (a.G D 2 1 - a.G D 2 1)*_ ; simp
  · change 0 ≤ (a.G D 2 2 - a.G D 2 2)*_ ; simp
  · change 0 ≤ (a.G D 2 3 - a.G D 2 3)*_ ; simp
  · change 0 ≤ (a.G D 2 4 - a.G D 2 4)*_ ; simp
  · simp [gZero]
  · change 0 ≤ (a.G D 2 1 - a.G D 3 1)*a.G D 2 1
    rw [tieC h.1.1 1 (by decide),sub_self,zero_mul]
  · change 0 ≤ (a.G D 2 2 - a.G D 3 2)*a.G D 2 2
    rw [tieC h.1.1 2 (by decide),sub_self,zero_mul]
  · apply orderNeg h 2 3 3 <;> simp [ideal] <;> linarith
  · apply orderNeg h 2 3 4 <;> simp [ideal] <;> linarith

end SeqFive

end
end Manuscript
