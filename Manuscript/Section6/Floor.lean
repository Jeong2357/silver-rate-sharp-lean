-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.ScaleLevel

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

lemma inLevel (hj : j ∈ cuts D y) (l : ℕ) : j ∈ level D y l := by
  obtain ⟨hs,h⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hs,(div_le_self (exp_pos y).le
    (one_le_pow₀ (by linarith [rho_gt_two] : 1 ≤ rho))).trans_lt h⟩

lemma baseAdmit (D : Data) (y : ℝ) : admissibleT D y (cuts D y) :=
  ⟨Subset.rfl,fun _ h => inLevel h 2⟩

lemma termLe (hp : 0 < y) (hc : 0 < C₁) (hq : 0 < c₁) :
    term D y k j ≤ tau D y C₁ c₁ k j + C₁/y := by
  unfold term tau
  split
  · linarith [div_pos hc hp,mul_pos hq (rpow_pos_of_pos hp ((-1:ℝ)/5))]
  · rw [neg_div];linarith

theorem floorFrom (ho : OrdinaryBlocks) : ThresholdFloor := by
  obtain ⟨C₁,hc,c₁,hq,C,hC,h⟩ := ho
  intro B hB
  obtain ⟨s₁,_,m₁,hm,h₁⟩ := h B hB
  obtain ⟨K,hK,s₂,_,m₂,_,h₂⟩ := Chain.assembleEstimate C₁ c₁ C 1 hc hq hC one_pos B hB
  refine ⟨K+C₁,by positivity,max 2 (max s₁ s₂),by simp,max m₁ m₂,le_max_of_le_left hm,?_⟩
  intro D hd y hy hh
  simp only [max_le_iff] at hy
  have hp : 0 < y := by linarith [hy.1]
  have hu := h₁ D (weakenStd hd (le_max_left ..)) y hy.2.1 hh
  let : Nonempty Block := ⟨tailBlock D 0⟩
  choose! L hL using hu
  have ha : assembly D y C₁ c₁ 1 (cuts D y) ∅ L (L 0) := ⟨baseAdmit D y,empty_subset _,by simp⟩
  have hb := h₂ D (weakenStd hd (le_max_right ..)) y hy.2.2 hh L hL _ _ _ ha
  simp only [notMem_empty,if_false] at hb
  have hz := Upper.pPos (zero_lt_one.trans hd.1) hp
  have hx : 0 < X y := exp_pos _
  have hw := massPos hd
  have he := (rpow_pos_of_pos hp _).trans_le (errorLower hd hy.1 hh).1
  have hf := compareF hd hp (by linarith : P D y/6 ≤ P D y)
  have hm' := mul_le_mul_of_nonneg_left (cutCount hd hh) (div_pos hc hp).le
  unfold ecount at hm'
  have hn := add_le_add hb hm'
  rw [← avgMul,← avgSum] at hn
  have hl := hf.trans (le_trans (avgMono hd.2.2.2.2.2.1.1 (by
    intro i _
    rw [mul_comm (C₁/y),← smul_eq_mul,Nat.cast_smul_eq_nsmul ℝ,← sum_const,← sum_add_distrib]
    exact sum_le_sum fun j _ => termLe hp hc hq)) hn)
  apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hx (-r))
  rw [neg_mul] at hl
  have hh' := mul_nonneg (mul_nonneg hw.le (rpow_pos_of_pos hx (-r)).le)
    (add_nonneg (div_pos hK hp).le (mul_pos hc he).le)
  simp only [div_eq_mul_inv] at hl hh' ⊢
  linarith

end Level

end
end Manuscript
