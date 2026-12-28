-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.JoinGain

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Join
variable {D : Data} {k j i : ℕ} {y ζ s t : ℝ}

theorem badBlock : BadBlockClaim := by
  refine ⟨4,by norm_num,?_⟩
  intro B _
  refine ⟨32,by norm_num,1000^4,by norm_num,?_⟩
  intro D hd y hy hh k j hkj hn hj hb A hA
  have hl := lambdaBig hd hy hh le_rfl
  obtain ⟨hw,hk,ht⟩ := Ramp.size hd hy hh (by norm_num) hj
  have hp := zero_lt_one.trans_le hw
  have hj' : 0 < D.b j := by linarith
  let m := mu D y (Ioc k j)
  let ζ := zeta (Λ D y) m A (D.b j)
  have hm : 0 ≤ m := muNonneg hp _
  obtain ⟨hz,hz',hc,hg⟩ := zetaBounds hl hm hA hj' hp (scaleStep (by linarith : 0 < Λ D y) hj)
  obtain ⟨s,h⟩ := Ramp.rampData hd hy hh (by norm_num) k j hkj hn hj hb
  obtain ⟨x,z,g,q,he⟩ := h (-ζ) (by rw [abs_neg,abs_of_pos hz]; exact hz')
  obtain ⟨x',z',g',q',he'⟩ := h ζ (by rw [abs_of_pos hz]; exact hz')
  let a : Line := ⟨x,z,g,q⟩
  let b : Line := ⟨x',z',g',q'⟩
  have ha : valid a D y k j (-ζ) s := he
  have hb' : valid b D y k j ζ s := he'
  obtain ⟨t,_,heq,ho⟩ := orthog hj' hkj ha hb'
  have hd' : 0 ≤ depth D y k j := by unfold depth; positivity
  have h₁ := depthBound (k:=k) hw hl hj
  obtain ⟨h₂,h₃⟩ := powerCost hl (one_le_exp_iff.mpr hm)
  refine ⟨join a b t,ok hj' hp hkj hn hz ha hb' t,ho,hg.trans (gainBound ha hb' hkj hj' hz hp heq),
    checkFits ha hb' t hz hw hA hc,absolute ha hb' t hw hkj (by positivity)
      (h₁.trans (mul_le_mul_of_nonneg_right h₂ hd')),?_⟩
  intro hs
  have he₂ : exp m ≤ 9 := by
    apply le_trans (exp_le_exp.mpr (shortMu hp (by linarith) hs))
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [exp_one_lt_d9,exp_pos 1]
  exact shortBlock ha hb' t hw hkj hk hs (h₁.trans (mul_le_mul_of_nonneg_right (h₃ he₂) hd'))

end Join

end
end Manuscript
