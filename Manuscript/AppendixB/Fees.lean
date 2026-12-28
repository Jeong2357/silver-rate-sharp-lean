-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.SpecialShort

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {C₁ c₁ C A K₀ : ℝ} {E : Finset ℕ} {L : ℕ → ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

def fee (D : Data) (y : ℝ) (k j : ℕ) :=
  (if long D y (Ioc k j) then log (Λ D y) else 0) + mu D y (Ioc k j)

lemma logHalf (hl : 2 ≤ Λ D y) : 1/2 ≤ log (Λ D y) :=
  le_trans (by linarith [Real.log_two_gt_d9]) (log_le_log (by norm_num) hl)

lemma feeLe (hl : 2 ≤ Λ D y) (k j : ℕ) : mu D y (Ioc k j) ≤ fee D y k j := by
  unfold fee
  split <;> linarith [logHalf hl]

lemma feePos (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) (k j : ℕ) :
    0 ≤ fee D y k j := (muNonneg hp _).trans (feeLe hl k j)

lemma tagLe (hp : 0 < Y D y) :
    (chargeIndex D y T i:ℝ) ≤ mu D y (tailSet D y T i)+1 := by
  rw [chargeIndex]
  split
  · exact (Nat.ceil_lt_add_one (muNonneg hp _)).le
  exact_mod_cast (show (0:ℝ) ≤ mu D y (tailSet D y T i)+1 by linarith [muNonneg hp (tailSet D y T i)])

lemma capCost (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) (hi : i ≤ D.n)
    (hj : j ∈ kept D y T i) :
    log (nextCap D y T i j) ≤ 6*log (Λ D y)+6*mu D y (Ioc j (afterEnd D y T i j)) := by
  unfold afterEnd nextCap
  dsimp only
  split
  · rw [cap,log_pow,log_mul (by linarith : Λ D y ≠ 0) (exp_pos _).ne',log_exp]
    push_cast; linarith
  next h =>
    rw [log_exp]
    have he := tagLe (T:=T) (i:=i) hp
    rw [tailSet,lastEq hi hj h] at he
    linarith [logHalf hl,muNonneg hp (Ioc j i)]

def rateCost (c₁ : ℝ) := 12 + 2*c₁
lemma tauCost (hl : 2 ≤ Λ D y) (hy : 2 ≤ y) (hc : 0 < C₁) (hc' : 0 < c₁)
    (h : 0 < D.b j) (k : ℕ) :
    tau D y C₁ c₁ k j ≤ rateCost c₁*log (Λ D y)+log (1+|D.b j|/Y D y) := by
  have h₀ : 0 < Λ D y := by linarith
  have hy' : 0 < y := by linarith
  have hx : 0 < X y := exp_pos _
  have hp : 0 < P D y := div_pos hx h₀
  have hz : 0 < Y D y := mul_pos hx h₀
  have hs := posSum D k j
  have he : D.b j/(sumPos D k j+P D y/6) ≤ 6*Λ D y^2*(1+|D.b j|/Y D y) := by
    apply (div_le_div_of_nonneg_left h.le (by positivity)
      (le_add_of_nonneg_left hs : P D y/6 ≤ sumPos D k j+P D y/6)).trans
    rw [P,Y,abs_of_pos h]
    field_simp
    <;> nlinarith [mul_pos h₀ hx]
  have hv := log_le_log (div_pos h (by positivity)) he
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num : (6:ℝ) ≠ 0) (by positivity),log_pow] at hv
  push_cast at hv
  have ht := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)
  have hm : y^((-1:ℝ)/5) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  rw [tau,rateCost]
  split <;> try rw [neg_div]
  all_goals linarith [logHalf hl,mul_le_mul_of_nonneg_left (logHalf hl) hc'.le,
    mul_le_mul_of_nonneg_left hm hc'.le,div_pos hc hy']

end Chain

end
end Manuscript
