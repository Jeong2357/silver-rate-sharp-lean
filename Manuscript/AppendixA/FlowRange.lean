-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FlowPositive

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

open Filter Topology MeasureTheory
variable {κ a b c d t : ℝ} {u v : ℝ → Plane} {i : Fin 2}

lemma strictCoord (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0)) (i : Fin 2) :
    StrictMono (fun z => u z i) := by
  apply strictMono_of_deriv_pos
  intro z
  rw [(coordDiff hu i z).deriv]
  exact (velBounds hw hk (staysPositive hw hk hu h₀ z) i).1

lemma ontoCoord (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0)) (i : Fin 2)
    (ha : 0 < a) : ∃ t, u t i = a := by
  let b := κ*log (a/u 0 i)
  have hp := h₀ i
  have hk' := zero_lt_one.trans_le hk
  have hc : Continuous (fun z => u z i) := continuous_iff_continuousAt.mpr
    (fun z => (coordDiff hu i z).continuousAt)
  have hh : exp (-(1/κ)*b)*a = u 0 i := by
    rw [show -(1/κ)*b = -log (a/u 0 i) by unfold b;field_simp,exp_neg,exp_log (div_pos ha hp)]
    field_simp
  have hm := increasingFactor hw hk hu i
  have hz : exp (-(1/κ)*0)*u 0 i = u 0 i := by simp
  have he : 0 < exp (-(1/κ)*b) := exp_pos _
  rcases le_total a (u 0 i) with h|h
  · have hb : b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk'.le
      (log_nonpos (div_pos ha hp).le ((div_le_one hp).mpr h))
    have hl : u b i ≤ a := le_of_mul_le_mul_left ((hm hb).trans_eq (hz.trans hh.symm)) he
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc hb hc.continuousOn (show a ∈ Set.Icc (u b i) (u 0 i)
      from ⟨hl,h⟩)
    exact ⟨t,ht⟩
  have hb : 0 ≤ b := mul_nonneg hk'.le (log_nonneg ((one_le_div hp).mpr h))
  have hl : a ≤ u b i := le_of_mul_le_mul_left ((hh.trans hz.symm).trans_le (hm hb)) he
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc hb hc.continuousOn (show a ∈ Set.Icc (u 0 i) (u b i)
    from ⟨h,hl⟩)
  exact ⟨t,ht⟩

def timeAt (u : ℝ → Plane) := Function.invFun (fun z => u z 0)
def graph (u : ℝ → Plane) (a : ℝ) := u (timeAt u a) 1
lemma timeEq (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0))
    (ha : 0 < a) : u (timeAt u a) 0 = a :=
  Function.invFun_eq (f:=fun z => u z 0) (ontoCoord hw hk hu h₀ 0 ha)

lemma atTime (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0))
    (t : ℝ) : timeAt u (u t 0) = t :=
  (strictCoord hw hk hu h₀ 0).injective (timeEq hw hk hu h₀ (staysPositive hw hk hu h₀ t 0))

lemma timeCont (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0))
    (ha : 0 < a) : ContinuousAt (timeAt u) a := by
  have hs := strictCoord hw hk hu h₀ 0
  have he := timeEq hw hk hu h₀ ha
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hl : u b 0 < a := (hs hb).trans_eq he
    filter_upwards [Ioi_mem_nhds ha,Ioi_mem_nhds hl] with z hz hz'
    exact hs.lt_iff_lt.mp (show u b 0 < u (timeAt u z) 0 by rw [timeEq hw hk hu h₀ hz]; exact hz')
  intro b hb
  have hl : a < u b 0 := he.symm.trans_lt (hs hb)
  filter_upwards [Ioi_mem_nhds ha,Iio_mem_nhds hl] with z hz hz'
  exact hs.lt_iff_lt.mp (show u (timeAt u z) 0 < u b 0 by rw [timeEq hw hk hu h₀ hz]; exact hz')

end Arc

end
end Manuscript
