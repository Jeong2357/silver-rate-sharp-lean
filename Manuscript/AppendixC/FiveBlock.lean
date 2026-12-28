-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Exceptional
import Manuscript.AppendixC.Input

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

theorem fiveBlock : FiveBlockClaim := by
  intro A ha C hc B hb
  obtain ⟨s,hs,M,hm,h⟩ := finer ha B hb
  obtain ⟨s',_,M',_,h'⟩ := Geometry.structureData B hb
  let R := 100+200*C
  have hr : 1 ≤ R := by unfold R;linarith
  refine ⟨max s (max s' (max ((100000*C)^5) ((124000*R*(A+100))^100))),
    hs.trans (le_max_left _ _),max M M',hm.trans (le_max_left _ _),?_⟩
  intro D hd t ht y hy a hv
  obtain ⟨hy₁,h₂⟩ := max_le_iff.mp hy.1
  obtain ⟨hy₂,h₃⟩ := max_le_iff.mp h₂
  obtain ⟨hC,hR⟩ := max_le_iff.mp h₃
  specialize h D (weakenStd hd (le_max_left _ _)) t ht y ⟨hy₁,hy.2⟩
  have hf := h a hv
  have hl := (scaleCentral D t ht (show D.H ≤ D.κ from le_trans (by linarith only [hd.2.1]) hd.2.2.1) y
    ⟨hs.trans hy₁,hy.2⟩).2
  refine ⟨formsBlock hf (endPos hd ht hy.2 hf).1,blockSmall hf hl,?_⟩
  let l := nxt (cuts D y) D.n a.u.j
  have hj := hv.1.1.2.1
  obtain ⟨hk,hn⟩ := mem_Icc.mp (mem_filter.mp hj).1
  have he : prev (cuts D y) l = a.u.j := prevNxt hj hn
  intro hgood
  constructor
  · intro a' hv' hj'
    have he' : a'.u.k = a.u.j := hv'.1.1.1.trans
      ((congrArg (prev (cuts D y)) hj').trans he)
    have hf' := h a' hv'
    have ho := formsBlock hf' (endPos hd ht hy.2 hf').1
    have ht' := entryFive hf' hc (by rw [he'];exact hk) ho
    rw [he',hj'] at ho ht'
    exact matching hd ht hy.2 hf hr hR ho ht'
  intro v hv' hv'' b ho ht'
  have hcut := hgood.1
  have hg₂ := hgood.2.1.2.1
  have hg₃ := hgood.2.1.2.2
  obtain ⟨_,u,hu,hu',hs'⟩ := h' D (weakenStd hd (le_max_right _ _)) t ht y
    ⟨hy₂,hy.2⟩ l hcut _ rfl hg₂ hg₃
  have hek := hu'.1.trans ((congrArg (prev (cuts D y)) hu).trans he)
  have hvu : u.valid D y := ⟨hu',by rw [hu];exact hgood⟩
  apply matching hd ht hy.2 hf hr hR ho
  rw [← hek] at ho ht' ⊢
  exact entryOrdinary hf.1.2.2.1 hc hC hl hvu hs' (by rw [hek];exact hk)
    (by rw [hu,hek]; exact hv') hv'' ho ht'

end SeqFive

end
end Manuscript
