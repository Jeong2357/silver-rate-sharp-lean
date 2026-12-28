-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Three
import Manuscript.Section7.OneLevel
import Manuscript.Section6.Floor
import Manuscript.Section7.JointLower
import Manuscript.Section4.Normalize
import Manuscript.Section5.UpperProof
import Manuscript.AppendixA.FourProof

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

theorem lowerThreshold : ThresholdFloor := Level.floorFrom Four.ordinaryBlocks
theorem oneThreshold : oneLevel := Level.oneLevelFrom Four.fourBlock
theorem lowerThree : ThreeThresholds := Level.threeFrom oneThreshold
theorem jointLower : JointLowerBound := Few.lowerFrom lowerThreshold lowerThree

theorem countByContradiction : CountBound := by
  by_contra hn
  obtain ⟨B,hB,make⟩ := normalization hn
  obtain ⟨c,hc,u,_,upper⟩ := Upper.upper
  obtain ⟨C,hC,q,hq,v,_,lower⟩ := jointLower B hB
  obtain ⟨z,_,hz⟩ := smallExponent (show 0 < c/2/C by positivity) hq
  let s := max z (max u v)
  have hs : C*s^(-q) ≤ c/2 := by
    rw [mul_comm];exact (le_div_iff₀ hC).mp (hz s (le_max_left _ _))
  obtain ⟨m,hm,hu⟩ := upper s (le_max_of_le_right (le_max_left _ _)) B hB
  obtain ⟨l,_,hl⟩ := lower s (le_max_of_le_right (le_max_right _ _))
  obtain ⟨D,hd,ha⟩ := make (max m l) (le_max_of_le_left hm)
  obtain ⟨t,ht⟩ := starExists hd.2.1
  have hpos := (massPos hd).trans_le (Few.massTotal hd s t)
  have h₁ := hu D (weakenStd hd (le_max_left _ _)) ((le_max_left _ _).trans ha) t ht
  have h₂ := hl D (weakenStd hd (le_max_right _ _)) t ht
  exact (mul_lt_mul_of_pos_right (show -c < -(C*s^(-q)) by linarith) hpos).not_ge
    (h₂.trans h₁)

end
end Manuscript
