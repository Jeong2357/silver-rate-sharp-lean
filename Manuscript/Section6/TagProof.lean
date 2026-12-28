-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Neighbours

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {y : ℝ} {i j l : ℕ} {T : Finset ℕ}

lemma muLe (hY : 0 < Y D y) (J : Finset ℕ) :
    (∑ v ∈ J, log (1+|D.b v|/Y D y)) ≤ mu D y J :=
  sum_le_sum fun v _ => le_add_of_nonneg_right (le_max_left _ _)

lemma muNonneg (hY : 0 < Y D y) (J : Finset ℕ) : 0 ≤ mu D y J :=
  le_trans (sum_nonneg fun _ _ => log_nonneg (le_add_of_nonneg_right
    (div_nonneg (abs_nonneg _) hY.le))) (muLe hY J)

lemma longPos (hY : 0 < Y D y) {J : Finset ℕ} (h : long D y J) : 0 < mu D y J := by
  obtain ⟨v,hv,hh⟩ : ∃ v ∈ J, 0 < |D.b v| := by
    by_contra! hn
    exact (not_le.mpr h) ((sum_nonpos hn).trans hY.le)
  have hv' : 0 < log (1+|D.b v|/Y D y) := log_pos (lt_add_of_pos_right _ (div_pos hh hY))
  exact hv'.trans_le ((single_le_sum (f:=fun u => log (1+|D.b u|/Y D y))
    (fun _ _ => log_nonneg (le_add_of_nonneg_right (by positivity))) hv).trans (muLe hY J))

lemma chargePos (hY : 0 < Y D y) :
    long D y (tailSet D y T i) ↔ 0 < chargeIndex D y T i := by
  unfold chargeIndex
  dsimp only
  split
  next h => exact iff_of_true h (Nat.ceil_pos.mpr (longPos hY h))
  next h => simp [h]

theorem sameTag (hY : 0 < Y D y) (hi : i ≤ D.n) (hl : l ≤ D.n)
    (hj : j ∈ kept D y T i) (he : tag D y T i = tag D y T l)
    (E : Finset ℕ) (L : ℕ → ℕ → Block) (b : ℕ → Block) (B : ℕ → ℕ → ℝ → Block) :
    j ∈ kept D y T l ∧ selectBlock D y T E L b B i j = selectBlock D y T E L b B l j := by
  have hR := keptEq he
  have hj' := hR ▸ hj
  have hd : chargeIndex D y T i = chargeIndex D y T l := congrArg Prod.snd he
  refine ⟨hj',?_⟩
  unfold selectBlock
  rw [hR,hd]
  by_cases hu : nxt (kept D y T l) D.n j ∈ kept D y T l
  · simp only [if_pos hu]
  have hu' : nxt (kept D y T i) D.n j ∉ kept D y T i := by rw [hR]; exact hu
  have hiff : long D y (Ioc j i) ↔ long D y (Ioc j l) := by
    have hiff' : long D y (tailSet D y T i) ↔ long D y (tailSet D y T l) := by
      rw [chargePos hY,chargePos hY,hd]
    rwa [tailSet,tailSet,lastEq hi hj hu',lastEq hl hj' hu] at hiff'
  simp only [if_neg hu,hiff]

lemma sizeLambda (hd : 4*D.H ≤ D.κ) (hH : 0 < D.H)
    (hK : 16 ≤ D.κ/D.H) (hy : 2 ≤ y) (hh : y < log D.H) :
    2 ≤ Λ D y ∧ 0 < Y D y ∧ Y D y < D.κ := by
  have hx : 0 < X y := exp_pos _
  have h₁ : X y < D.H := (lt_log_iff_exp_lt hH).mp hh
  have hk : 0 < D.κ := by linarith
  have ht : 16 ≤ D.κ/X y := hK.trans (div_le_div_of_nonneg_left hk.le hx h₁.le)
  have hl : 2 ≤ Λ D y := by
    apply le_min
    · exact (show (2:ℝ) ≤ 2^8 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hy _)
    by_contra! h
    have h' := pow_lt_pow_left₀ h (rpow_nonneg (div_nonneg hk.le hx.le) _) (by norm_num : (4:ℕ) ≠ 0)
    rw [fourth (div_nonneg hk.le hx.le)] at h'
    linarith
  have hp : 0 < Λ D y := by linarith
  refine ⟨hl,mul_pos hx hp,?_⟩
  have hu := (scaleInequalities (D:=D) (by linarith : 1 ≤ y) hk).1
  apply (div_lt_one hk).mp
  apply hu.trans_lt
  rw [zpow_neg, zpow_ofNat]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by linarith) (by decide))

end
end Manuscript
