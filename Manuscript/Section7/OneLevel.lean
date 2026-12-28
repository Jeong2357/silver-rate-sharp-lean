-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Scalar
import Manuscript.Section6.IntegralError
import Manuscript.Section7.LevelPlan

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

lemma below (hd : D.std B M) (ht : star t D.H) (hy : 2 ≤ y) (hy' : y ≤ t) :
    y < log D.H := by
  apply hy'.trans_lt
  rw [lt_log_iff_exp_lt hd.2.1,← ht.2]
  exact lt_mul_of_one_lt_right (exp_pos _) (one_lt_pow₀ (by linarith) (by decide : (32:ℕ) ≠ 0))

lemma countBetter (hd : D.std B M) (hh : y < log D.H) :
    ecount D (better D y) ≤ D.mass*(X y)^(-r) := by
  apply le_trans _ (cutCount hd hh)
  apply avgMono hd.2.2.2.2.2.1.1
  intro i _
  exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset ..)))

theorem oneLevelFrom (ho : FirstPoint) : oneLevel := by
  obtain ⟨C₁,hc,c₁,hq,C,hC,h⟩ := ho
  obtain ⟨A,hA,h₁⟩ := Back.scalarLemma
  obtain ⟨R,hR,h₂⟩ := fiveGain A hA
  refine ⟨_,hc,_,hq,?_⟩
  intro B hB
  obtain ⟨K,hK,h₃⟩ := Chain.assembleEstimate C₁ c₁ C (8+C₁) hc hq hC (by positivity) B hB
  obtain ⟨s,_,m,hm,hw⟩ := both (centralFromUniform (h B hB)) (both (h₁ B hB)
    (both (h₂ B hB) (both (centralFromUniform h₃) (both (finer hA B hB) (fiveBlock A hA C hC B hB)))))
  refine ⟨K+R,by positivity,max 2 s,by simp,_,hm,?_⟩
  intro D hd t ht y hy u hu l hl
  obtain ⟨h₀,hs⟩ := max_le_iff.mp hy.1
  have hh := below hd ht h₀ hy.2
  obtain ⟨⟨L,hL⟩,hscl,hgain,hasm,hfine,hblock⟩ := hw D hd t ht y ⟨hs,hy.2⟩
  have hv : ∀ j ∈ better D y, (u j).valid D y := fun j hj =>
    ⟨(hu j hj).1,by rw [(hu j hj).2]; exact (mem_filter.mp hj).2.1⟩
  choose! ξ hξ using hscl
  let a : ℕ → Five := fun j => ⟨u j,ξ (u j)⟩
  have ha : ∀ j ∈ better D y, (a j).valid D y A ∧ (a j).u.j = j :=
    fun j hj => ⟨⟨hv j hj,hξ (u j) (hv j hj)⟩,(hu j hj).2⟩
  have hp := plan hd ht (by linarith) hy.2 hc hq hL ha hfine hblock hl
  have hr := hasm L (fun k j hk => (hL k j hk).1) _ _ _ hp
  have he := (rpow_pos_of_pos (by linarith : 0 < y) _).trans_le (errorLower hd h₀ hh).1
  have hn := mul_le_mul_of_nonneg_left (countBetter hd hh) (mul_pos hR he).le
  unfold ecount at hn
  have h' := add_le_add hr hn
  rw [← avgMul,← avgSum] at h'
  dsimp only
  apply le_trans _ (h'.trans_eq (by ring))
  apply avgMono hd.2.2.2.2.2.1.1
  intro i _
  let T := partitionCuts D y l
  have hsum : R*errorTerm D y*((better D y).filter (· ≤ i)).card =
      ∑ j ∈ T.filter (· ≤ i), if j ∈ better D y then R*errorTerm D y else 0 := by
    rw [← sum_filter,show (T.filter (· ≤ i)).filter (· ∈ better D y) =
      (better D y).filter (· ≤ i) by
        ext j
        simp only [mem_filter]
        exact ⟨fun q => ⟨q.2,q.1.2⟩,fun q => ⟨⟨hp.2.1 q.1,q.2⟩,q.1⟩⟩,
      sum_const,nsmul_eq_mul,mul_comm]
  rw [hsum,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hj : j ∈ better D y
  · simp only [if_pos hj]
    have hg := hgain _ (ha j hj).1
    have hk := (ha j hj).1.1.1.1
    rw [(ha j hj).2,← specialPrev hj hl] at hk
    dsimp only at hg
    rw [(ha j hj).2,hk] at hg
    exact (sub_le_iff_le_add.mp hg).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (errorLower hd h₀ hh).1 hR.le))
  simp only [if_neg hj,add_zero,le_refl]

end Level

end
end Manuscript
