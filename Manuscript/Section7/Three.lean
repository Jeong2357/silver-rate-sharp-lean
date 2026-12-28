-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Remaining
import Manuscript.Section7.Absorb

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

set_option maxHeartbeats 2000000 in
theorem threeFrom (ho : oneLevel) : ThreeThresholds := by
  obtain ⟨C₁,hc,c₁,hq,h₁⟩ := ho
  obtain ⟨R,hr,h₂⟩ := Runs.remaining
  obtain ⟨A,hA,h₃⟩ := Back.scalarLemma
  obtain ⟨s,hs,habs⟩ := absorb hr hc hq
  intro B hB
  obtain ⟨K,hk,h₄⟩ := h₁ B hB
  obtain ⟨s',_,m,hm,h⟩ := both h₄ (both (h₂ B hB) (both (h₃ B hB)
    (both (finer hA B hB) (both (Geometry.structureData B hB)
      (both (centralFromUniform (oneError B hB)) (levelEstimate B hB))))))
  refine ⟨K+36+C₁*R,by positivity,max s s',hs.trans (le_max_left ..),_,hm,?_⟩
  intro D hd t ht y hy
  obtain ⟨hy₁,hy₂⟩ := max_le_iff.mp hy.1
  have h₀ := hs.trans hy₁
  have hp := zero_lt_one.trans_le h₀
  obtain ⟨ho,hr',hsc,hf,hg,he,hf'⟩ := h D hd t ht y ⟨hy₂,hy.2⟩
  have hn : ∀ j ∈ negatives D y, sumPos D (prev (cuts D y) j) j ≤ 6*X y := by
    intro j hj
    obtain ⟨hj,hg',_⟩ := mem_filter.mp hj
    exact (hg _ hj _ rfl hg'.2.1 hg'.2.2).1
  have hsplit : ∀ j ∈ better D y, ∃ u : Split, u.valid D y ∧ u.j = j := by
    intro j hj
    have hv := (mem_filter.mp hj).2.1
    obtain ⟨_,u,hu,hp',_⟩ := hg _ hv.1 _ rfl hv.2.1.2.1 hv.2.1.2.2
    exact ⟨u,⟨hp',by rw [hu];exact hv⟩,hu⟩
  let : Nonempty Split := ⟨⟨0,0,0,0,0⟩⟩
  choose! u hu using hsplit
  choose! ξ hξ using hsc
  let a : ℕ → Five := fun j => ⟨u j,ξ (u j)⟩
  have hv : ∀ j ∈ better D y, fine D y A (a j) ∧ (a j).u.j = j :=
    fun j hj => ⟨hf (a j) ⟨(hu j hj).1,hξ (u j) (hu j hj).1⟩,(hu j hj).2⟩
  have hv' : ∀ j ∈ better D y, (u j).pivots D y ∧ (u j).j = j :=
    fun j hj => ⟨(hu j hj).1.1,(hu j hj).2⟩
  have hw (l : ℕ) (hl : l ≤ 2) :
      -(2:ℝ)^l*(X y)^(-r)*F D (y-l*log rho)+bonus c₁ y l*missedNeg D y ≤
      K*D.mass*(X y)^(-r)*errorTerm D y+correction D y a l+36+
        C₁/y*(R*(1+missed D y+missedNeg D y)) := by
    apply le_trans (add_le_add_left (hf' l hl) _)
    apply le_trans (combine hd hp hc hq hn hv hl)
    exact add_le_add (add_le_add (add_le_add (ho u hv' l hl) le_rfl) le_rfl)
      (mul_le_mul_of_nonneg_left (hr' l hl) (div_pos hc hp).le)
  apply conclude hd h₀ hk hr hc (habs y hy₁) he
  have v₁ := hw 0 (by decide)
  have v₂ := hw 1 (by decide)
  have v₃ := hw 2 (by decide)
  norm_num [bonus] at v₁ v₂ v₃
  unfold three
  linarith only [v₁,v₂,v₃,weighted hv]

end Level

end
end Manuscript
