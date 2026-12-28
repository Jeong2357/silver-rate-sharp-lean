-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.Averaging

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

lemma partialMass (hj : j ∈ right D σ s) :
    (sumPos D (prev (right D σ s) j) j)^r ≤
    (X s)^r * ((Ioo (prev (right D σ s) j) j).card:ℝ) := by
  let k := prev (right D σ s) j
  have hx : 0 < X s := exp_pos _
  have hh (i : ℕ) (hi : i ∈ Ioo k j) : max (D.b i) 0 ≤ X s := by
    obtain ⟨ha,hb⟩ := mem_Ioo.mp hi
    apply max_le _ hx.le
    by_contra! h
    have ht := (mem_Icc.mp (mem_filter.mp hj).1).2
    have hu : i ∈ right D σ s := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
    exact ha.not_ge (lePrev hu hb)
  have hu : sumPos D k j ≤ X s * ((Ioo k j).card:ℝ) := by
    apply (sum_le_card_nsmul _ _ _ hh).trans
    rw [nsmul_eq_mul,mul_comm]
  apply (rpow_le_rpow (posSum _ _ _) hu r_pos.le).trans
  rw [mul_rpow hx.le (Nat.cast_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ((Ioo k j).card:ℝ)^r ≤ (Ioo k j).card
  by_cases h : (Ioo k j).card = 0
  · rw [h,Nat.cast_zero,zero_rpow r_pos.ne']
  exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) r_lt_one.le).trans_eq (rpow_one _)

lemma disjointIntervals (T : Finset ℕ) :
    (T : Set ℕ).PairwiseDisjoint (fun j => Ioo (prev T j) j) := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨a,b⟩ := mem_Ioo.mp hv
  obtain ⟨c,d⟩ := mem_Ioo.mp hw
  rcases hne.lt_or_gt with h|h
  · exact b.not_ge ((lePrev hi h).trans c.le)
  exact d.not_ge ((lePrev hj h).trans a.le)

lemma baseBound (D : Data) (s : ℝ) (hσ : σ ≤ D.n) :
    base D (right D σ s) ≤ gamma*(X s)^r*D.n := by
  let T := right D σ s
  have hh : T.biUnion (fun j => Ioo (prev T j) j) ⊆ Icc 1 D.n := by
    intro i hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    have hu := (mem_Icc.mp (mem_filter.mp hj).1).2
    obtain ⟨hv,hw⟩ := mem_Ioo.mp hij
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hc := card_le_card hh
  rw [card_biUnion (disjointIntervals T),Nat.card_Icc,Nat.add_sub_cancel] at hc
  rw [base,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ gamma_pos.le
  apply (sum_le_sum (fun j hj => partialMass hj)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (rpow_pos_of_pos (exp_pos s) r).le
  exact_mod_cast hc

lemma initialBound (hd : D.std B M) (s : ℝ) :
    U D s ≤ gamma*(X s)^r*D.n := by
  have hw := hd.2.2.2.2.2.1.1
  rw [uEq]
  exact (avgMono hw (g:=fun _ => gamma*(X s)^r*D.n) (fun _ h => baseBound D s h)).trans_eq
    (avgConst hw _)

end Upper

end
end Manuscript
