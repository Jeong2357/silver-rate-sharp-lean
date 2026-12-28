-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.FeeSum

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

variable {C₁ c₁ C A K₀ : ℝ} {E : Finset ℕ} {L : ℕ → ℕ → Block} {B : ℕ → ℕ → ℝ → Block}

lemma muMono (hp : 0 < Y D y) {I J : Finset ℕ} (h : I ⊆ J) : mu D y I ≤ mu D y J := by
  apply sum_le_sum_of_subset_of_nonneg h
  intro v _ _
  exact add_nonneg (log_nonneg (le_add_of_nonneg_right (by positivity))) (le_max_left _ _)

lemma budgetMu (hl : 2 ≤ Λ D y) : mu D y (Ioc 0 i) ≤ budget D y T i :=
  le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith)))

lemma budgetSpent (hl : 2 ≤ Λ D y) (ha : admissibleT D y T) : spent D y T i ≤ budget D y T i :=
  (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by linarith)))).trans_eq
    (spentExact ha i)

lemma bigFee (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) (hy : 2 ≤ y) (hc : 0 < C₁) (hc' : 0 < c₁)
    (ha : assembly D y C₁ c₁ A T E L b) (i : ℕ) :
    (∑ j ∈ T.filter (· ≤ i), due D y C₁ c₁ T E b j) ≤
    (∑ j ∈ kept D y T i, due D y C₁ c₁ T E b j)+(rateCost c₁+1)*budget D y T i := by
  let U := (T.filter (· ≤ i)) \ kept D y T i
  let V := (Icc 1 i).filter fun j => Y D y < D.b j
  have hs : kept D y T i ⊆ T.filter (· ≤ i) :=
    fun _ hj => mem_filter.mpr ⟨keptSub _ _ _ _ hj,keptLe hj⟩
  have hU : U ⊆ V := by
    intro j hj
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hj
    obtain ⟨hj,hi⟩ := mem_filter.mp hm
    have h₁ := (mem_Icc.mp (mem_filter.mp (ha.1.2 hj)).1).1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h₁,hi⟩,lt_of_not_ge
      (fun h => hn (mem_filter.mpr ⟨hj,hi,h⟩))⟩
  have he : U ⊆ Ioc 0 i := by
    intro j hj
    exact mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp (hU hj)).1)
  have hj (j : ℕ) (hj : j ∈ U) :
      due D y C₁ c₁ T E b j ≤ rateCost c₁*log (Λ D y)+log (1+|D.b j|/Y D y) := by
    have h' := (mem_filter.mp (hU hj)).2
    rw [due,if_neg (fun h => h'.not_ge (endShort ha h))]
    exact tauCost hl hy hc hc' (hp.trans h') _
  have hm : (U.card:ℝ)*log (Λ D y) ≤ budget D y T i := by
    have hu : U.card ≤ many D y T i := (card_le_card hU).trans (Nat.le_add_left _ _)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) (log_nonneg (by linarith : 1 ≤ Λ D y))).trans
      (le_add_of_nonneg_right (muNonneg hp _))
  rw [← sum_sdiff hs,add_comm (∑ _ ∈ _ \ _, _)]
  apply add_le_add le_rfl
  apply (sum_le_sum hj).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hr : 0 < rateCost c₁ := by unfold rateCost; positivity
  linarith only [mul_le_mul_of_nonneg_left hm hr.le,
    (muLe hp U).trans ((muMono hp he).trans (budgetMu (T:=T) hl))]

end Chain

end
end Manuscript
