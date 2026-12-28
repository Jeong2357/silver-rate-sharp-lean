-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Fees

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {C₁ c₁ C A K₀ : ℝ} {E : Finset ℕ} {L : ℕ → ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

def K (c₁ K₀ : ℝ) := rateCost c₁+2*K₀+12

lemma Kpos (hc : 0 < c₁) (hk : 0 < K₀) : 0 < K c₁ K₀ := by
  unfold K rateCost;positivity

lemma costPos (ha : admissibleT D y T) (hj : j ∈ T) : 0 < D.b j :=
  lt_trans (div_pos (exp_pos _) (pow_pos (by linarith [rho_gt_two] : 0 < rho) _))
    (mem_filter.mp (ha.2 hj)).2

lemma basicFee (hl : 2 ≤ Λ D y) (hp : 0 < Y D y)
    (hi : i ≤ D.n) (hj : j ∈ kept D y T i) (hr : replaceAt D y T i j) :
    let k := prev (kept D y T i) j
    let l := afterEnd D y T i j
    log (Λ D y) + mu D y (Ioc k j)+mu D y (Ioc j l) ≤ fee D y k j+fee D y j l := by
  dsimp only
  unfold fee
  unfold replaceAt at hr
  split_ifs <;> first | linarith [logHalf hl] | tauto

lemma badFee (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) (hy : 2 ≤ y)
    (hc : 0 < C₁) (hc' : 0 < c₁) (hk : 0 < K₀)
    (ha : assembly D y C₁ c₁ A T E L b) (hb : badFamily D y K₀ B)
    (hi : i ≤ D.n) (hj : j ∈ kept D y T i) (hr : replaceAt D y T i j) :
    let k := prev (kept D y T i) j
    let l := afterEnd D y T i j
    tau D y C₁ c₁ (prev T j) j ≤ (selectBlock D y T E L b B i j).gain k j+
      K c₁ K₀*(fee D y k j+fee D y j l) := by
  intro k l
  have hv := (badAt (E:=E) (b:=b) (L:=L) hl hp ha.1 hb hj hr).2.2.1
  have hm := costPos ha.1 (keptSub _ _ _ _ hj)
  have h₁ := tauCost hl hy hc hc' hm (prev T j)
  have h₂ : log (1+|D.b j|/Y D y) ≤ mu D y (Ioc k j) := by
    apply le_trans _ (muLe hp _)
    have hj' := (mem_Icc.mp (mem_filter.mp (ha.1.2 (keptSub _ _ _ _ hj))).1).1
    apply single_le_sum _ (mem_Ioc.mpr ⟨prevLt _ hj',le_rfl⟩)
    intro v _
    exact log_nonneg (le_add_of_nonneg_right (by positivity))
  have h₃ := capCost hl hp hi hj
  have h₄ := basicFee hl hp hi hj hr
  have h₅ := mul_le_mul_of_nonneg_left h₄ (Kpos hc' hk).le
  have hs := muNonneg hp (Ioc k j)
  have ht := muNonneg hp (Ioc j l)
  have h₆ := logHalf hl
  have hz : 0 < log (Λ D y) := by linarith
  have h₇ : 0 < rateCost c₁ := by unfold rateCost;positivity
  unfold K at h₅ ⊢
  dsimp only [k,l] at *
  linarith only [hv,h₁,h₂,h₃,h₅,hs,ht,hz,mul_nonneg h₇.le hs,mul_nonneg h₇.le ht,
    mul_nonneg hk.le hs,mul_nonneg hk.le ht,mul_nonneg hk.le hz.le]

end Chain

end
end Manuscript
