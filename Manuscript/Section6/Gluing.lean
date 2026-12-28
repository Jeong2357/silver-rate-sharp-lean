-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Assemble

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Glue
variable {D : Data} {k j l m i u : ℕ} {a b c : Block}

theorem gluing : GluingClaim := by
  intro D hk m J B hm hz _ hb hf
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨w,hw,ht,_⟩ := assemble m J B hb hf
    rw [hz] at hw
    obtain ⟨v,h₀,hx,T,hT⟩ := realization hk hw
    refine ⟨v,h₀,hx,?_⟩
    intro i hi
    obtain ⟨s,hs,V,hV⟩ := ht i hi
    refine ⟨s,hs,T.comp V,?_⟩
    intro u hu
    have hm : MonotoneOn J (Set.Iic (m+1)) := by
      apply monotoneOn_of_le_add_one Set.ordConnected_Iic
      intro i _ _ hj
      exact (hb i (by change i+1 ≤ m+1 at hj;omega)).1.le
    have he := hm (Nat.succ_le_of_lt hi) Set.self_mem_Iic (Nat.succ_le_of_lt hi)
    rw [hT _ ((mem_Icc.mp hu).2.trans he),hV u hu,map_smul]
    rfl

end Glue

end
end Manuscript
