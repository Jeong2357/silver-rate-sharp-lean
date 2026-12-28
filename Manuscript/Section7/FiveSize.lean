-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveMass

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma gLimit (h : precise D y A a) (l : Fin 4) (v : Fin 5) : |a.G D l v| ≤ 7 := by
  have h₁ := abs_le.mp (table h l v)
  have h₂ := abs_le.mp (idealSize l v)
  rw [abs_le]; constructor <;> linarith [(eSmall h).2.1]

lemma initSize (h : precise D y A a) (v : Fin 5) :
    let S := sumPos D a.u.k a.u.j
    abs (|a.init D y v| - S) ≤ 400*e A y*S := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h.1.1.1
  have hk := ((ha.trans hb).trans hc).trans hj
  have hx := xiPos h.1 v le_rfl hk
  have he : |a.init D y v| = a.ξ (a.nextV v a.u.k) a.u.k* |a.G D 0 v| := by
    rw [Five.init,Five.x,if_neg hk.ne,Five.phase,if_pos ha,abs_mul,abs_of_pos hx]
  have hm : |sumPos D a.u.k (a.nextV v a.u.k)| ≤ sumPos D a.u.k a.u.j := by
    rw [abs_of_nonneg (posSum _ _ _)]
    exact sum_le_sum_of_subset_of_nonneg
      (Ioo_subset_Ioo_right (nextMem h.1 v hk).2.1) (fun i _ _ => le_max_right _ _)
  have hu := (abs_abs_sub_abs_le _ _).trans (table h 0 v)
  have h₃ := mulErr (nearXi h v le_rfl hk) hu hm
    (show abs (|a.G D 0 v|) ≤ 7 by rw [abs_abs]; exact gLimit h _ _)
  dsimp only
  rw [he]
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add h₃ (absIdeal h v)).trans
  have hs := (center h).1
  have hd := (eSmall h).2.2.1
  have hA := h.2.2.2.1
  have ht := posSum D a.u.k a.u.j
  unfold e
  linarith only [mul_le_mul_of_nonneg_left hs hd.le,
    mul_le_mul_of_nonneg_left hs (mul_pos hA hd).le,
    mul_nonneg hd.le ht,mul_nonneg (mul_pos hA hd).le ht]

lemma normRatio (h : precise D y A a) (v : Fin 5) :
    |sumPos D a.u.k a.u.j/|a.init D y v| - 1| ≤ 800*e A y := by
  have hx := abs_le.mp (initSize h v)
  have hs := (center h).1
  obtain ⟨he,hu,_,_,_,hp⟩ := eSmall h
  have ht : 0 < sumPos D a.u.k a.u.j := by linarith
  have h₁ : sumPos D a.u.k a.u.j/2 ≤ |a.init D y v| := by
    linarith [mul_le_mul_of_nonneg_right hu ht.le]
  have hm : 0 < |a.init D y v| := by linarith
  rw [div_sub' hm.ne',mul_one,abs_div,abs_abs,div_le_iff₀ hm,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ he.le]

end SeqFive

end
end Manuscript
