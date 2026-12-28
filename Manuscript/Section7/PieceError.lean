-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.PiecesLog

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def K (A : ℝ) := 48*A+28

lemma logBound (h : fine D y A a) (hl : Λ D y = y^8) (v : Fin 5) :
    log |a.init D y v| + theta D y a.u v - log (D.b a.u.j) ≤ K A*y^(-8:ℤ) := by
  obtain ⟨hv,_,hy,ha,hp,_,_⟩ := h.1
  have hy' : 1 ≤ y := le_trans (by norm_num) hy
  have hz : 0 < y^(-8:ℤ) := zpow_pos (by linarith) _
  have he := (smallP hy' hl).1
  have hx := (eSmall h.1).2.2.2.2.2
  have h₁ (i : ℕ) (hi : i ∈ starts a v) :
      log (fromX a v i) - log (fromL a D y v i) ≤ 12*A*y^(-8:ℤ) := by
    obtain ⟨hk,hj⟩ := mem_Ico.mp (startRange' hv hi)
    obtain ⟨ht,_,hm⟩ := nextMem hv v hj
    obtain ⟨ht',_,hu⟩ := (hv.2 _ hm).2.2 _ (mem_Ico.mpr ⟨hk,ht⟩)
    have hs : X y/12 ≤ fromL a D y v i := by unfold fromL; linarith [lowerPiece h hi]
    apply logGap ht' (by linarith)
    have hh : fromX a v i - fromL a D y v i ≤ A*P D y := by unfold fromX fromL;linarith
    apply hh.trans
    rw [he]
    linarith [mul_le_mul_of_nonneg_left hs (mul_pos ha hz).le]
  have h₂ (i : ℕ) (hi : i ∈ subsets a.u v) :
      log (D.b i)-log (D.b i-1) ≤ 7*y^(-8:ℤ) := by
    have hu := (pivotCost h.1 (subPiv _ _ hi)).1
    apply logGap (by linarith) (by linarith)
    linarith [mul_le_mul_of_nonneg_left (show X y ≤ 7*(D.b i-1) by linarith) hz.le]
  have h₃ := (sizeCuts hv v).2.2.2
  have h₄ : (subsets a.u v).card ≤ 4 := (card_le_card (subset_insert _ _)).trans h₃
  have h₅ := (sum_le_card_nsmul _ _ _ h₁).trans (nsmul_le_nsmul_left (by positivity) h₃)
  have h₆ := (sum_le_card_nsmul _ _ _ h₂).trans (nsmul_le_nsmul_left (by positivity) h₄)
  rw [sum_sub_distrib,nsmul_eq_mul] at h₅ h₆
  rw [logInitial h,logTheta h,K]
  norm_num at h₅ h₆ ⊢
  linarith

end SeqFive

end
end Manuscript
