-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Maximum
import Manuscript.Section5.UpperLimit

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

lemma terminalSmall (hd : D.std B M) {ε : ℝ} (he : 0 < ε)
    (hs : exp (max 1 ((2*p/ε)^p)) ≤ M) (hk : ((2*p/ε)^p)^4 ≤ M) :
    (p-ε/2)*D.mass ≤ endpoint D (log D.H) := by
  have hH := hd.2.1
  have hp := p_pos
  let L := (2*p/ε)^p
  have hL : 0 < L := by unfold L; positivity
  have h₁ := (le_log_iff_exp_le hH).mpr (hs.trans hd.2.2.2.2.1.1)
  have h₂ : 1 ≤ log D.H := (le_max_left _ _).trans h₁
  have h₃ := zero_lt_one.trans_le h₂
  have hx : X (log D.H) = D.H := exp_log hH
  have hl : L ≤ Λ D (log D.H) := by
    refine le_min (((le_max_right _ _).trans h₁).trans (le_self_pow₀ h₂ (by decide))) ?_
    rw [hx]
    have hv := hk.trans hd.2.2.2.2.1.2.1
    have hκ := zero_lt_one.trans hd.1
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
    rwa [fourth (by positivity)]
  have hl' : 0 < Λ D (log D.H) := hL.trans_le hl
  have he' : (2*p/ε) ≤ (Λ D (log D.H))^r := by
    have hh := rpow_le_rpow hL.le hl r_pos.le
    unfold L at hh
    rwa [← rpow_mul (by positivity),pr,rpow_one] at hh
  have hu := terminalBound hd h₃
  rw [P,hx,div_rpow hH.le hl'.le] at hu
  apply le_trans _ hu
  rw [Data.mass,W,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hd.2.2.2.1)
  have hz : p* (D.H^r / (Λ D (log D.H))^r) ≤ ε/2 * D.H^r := by
    rw [← mul_div_assoc,div_le_iff₀ (rpow_pos_of_pos hl' r)]
    linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp he') (rpow_pos_of_pos hH r).le]
  linarith

theorem ends : upperEnds := by
  intro ε he
  refine ⟨1,le_rfl,?_⟩
  intro s hs B _
  let K := exp (max 1 ((2*p/ε)^p))
  let M := max K (max (((2*p/ε)^p)^4) (2*gamma*(X s)^r/ε))
  have h₁ : K ≤ M := le_max_left _ _
  have h₂ := (show (1:ℝ) ≤ K from one_le_exp (zero_le_one.trans (le_max_left _ _))).trans h₁
  refine ⟨M,h₂,?_⟩
  intro D hd hu
  have h₃ := terminalSmall hd he h₁ ((le_max_left _ _).trans (le_max_right _ _))
  have h₄ := (le_log_iff_exp_le hd.2.1).mpr (h₁.trans hd.2.2.2.2.1.1)
  have h₅ : 0 < log D.H := zero_lt_one.trans_le ((le_max_left _ _).trans h₄)
  refine ⟨endpoint D (log D.H),upperLimit (zero_lt_one.trans hd.1) h₅,?_⟩
  have hn : 0 < D.n := by
    have h := hd.2.2.2.1.trans (Nbound hd.2.2.2.2.2.1.1 D.h D.H)
    exact_mod_cast (zero_lt_one.trans_le h)
  have hx : 2*gamma*(X s)^r/ε ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hh := (le_div_iff₀ (by positivity : 0 < (D.n:ℝ))).mp (hx.trans hu)
  rw [div_mul_eq_mul_div,div_le_iff₀ he] at hh
  linarith only [h₃,hh,initialBound hd s]

end Upper

end
end Manuscript
