-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.UpperGain

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

lemma both {f g : Data → ℝ → Prop} (h : centralAt B f) (h' : centralAt B g) :
    centralAt B fun D y => f D y ∧ g D y := by
  obtain ⟨s,hs,m,hm,h⟩ := h
  obtain ⟨s',_,m',_,h'⟩ := h'
  refine ⟨max s s',hs.trans (le_max_left ..),max m m',hm.trans (le_max_left ..),?_⟩
  intro D hd t ht y hy
  exact ⟨h D (weakenStd hd (le_max_left ..)) t ht y ⟨(max_le_iff.mp hy.1).1,hy.2⟩,
    h' D (weakenStd hd (le_max_right ..)) t ht y ⟨(max_le_iff.mp hy.1).2,hy.2⟩⟩

lemma plan (hd : D.std B M) (ht : star t D.H) (hy : 1 ≤ y) (hy' : y ≤ t)
    (hc : 0 < C₁) (hq : 0 < c₁) {L : ℕ → ℕ → Block}
    (ho : ∀ k j, ordinaryInput D y k j →
      ordinary D y C₁ c₁ C k j (L k j) ∧ firstBounds D y C k j (L k j))
    {a : ℕ → Five} (hv : ∀ j ∈ better D y, (a j).valid D y A ∧ (a j).u.j = j)
    (hf : ∀ v : Five, v.valid D y A → fine D y A v)
    (hb : ∀ v : Five, v.valid D y A →
      let b := v.block D y
      let j := v.u.j
      let k := v.u.k
      let l := nxt (cuts D y) D.n j
      b.ok D k j ∧ b.small D y k j ∧ (good D y l →
        (∀ v' : Five, v'.valid D y A → v'.u.j = l → fits k j l b (v'.block D y)) ∧
        ∀ w ∈ Ioc j l, X y/rho^2 < D.b w → ∀ e : Block, e.ok D j w →
          firstBounds D y C j w e → fits k j w b e))
    (hl : l ≤ 2) :
    assembly D y C₁ c₁ (8+C₁) (partitionCuts D y l) (better D y) L
      (fun j => (a j).block D y) := by
  have ha := partAdmit D y hl
  refine ⟨ha,fun _ hj => ha.1 (mem_filter.mp hj).1,?_⟩
  intro j hj
  let T := partitionCuts D y l
  let u := nxt T D.n j
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := nextTwo ha hj
  obtain ⟨hvalid,he⟩ := hv j hj
  have hk := hvalid.1.1.1
  rw [he] at hk
  obtain ⟨ho',hs,hnext⟩ := hb _ hvalid
  have hu := hf _ hvalid
  have hg := upperGain hd ht hy' hu hc hq ho'
  have hr := orthogonal (le_trans (by norm_num) hu.1.2.2.1) hvalid
  have hgood := (mem_filter.mp hj).2.1
  have hY := kY hgood hy (scaleCentral D t ht (by linarith [hd.2.2.1,hd.2.1]) y ⟨hy,hy'⟩).2
  rw [he,hk] at ho' hs hg hr hnext
  obtain ⟨hf',hg'⟩ := hnext (mem_filter.mp hj).2.2.1
  dsimp only
  rw [specialPrev hj hl]
  refine ⟨h₁,h₂,h₃,h₄,ho',hr,hs,hgood.2.1.1.1,h₅,h₆,hY,?_,?_,hg⟩
  · exact hg' u (mem_Ioc.mpr ⟨h₃,h₇⟩) h₈.2.2.2 _ (ho _ _ h₈).1.1 (ho _ _ h₈).2
  intro hu'
  have e : u = nxt (cuts D y) D.n j := le_antisymm h₇ (nxtLe (mem_filter.mp hu').1 h₃)
  have q := hf' _ (hv u hu').1 ((hv u hu').2.trans e)
  rw [← e] at q
  exact q

end Level

end
end Manuscript
