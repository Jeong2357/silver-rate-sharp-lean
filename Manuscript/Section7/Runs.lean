-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Neighbours
import Manuscript.Section6.Errors

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Runs
variable {D : Data} {y : ℝ} {l i a b : ℕ}

def part (D : Data) (y : ℝ) (l i : ℕ) :=
  (partitionCuts D y l \ better D y).filter (· ≤ i)
def outside (D : Data) (y : ℝ) (i : ℕ) :=
  (cuts D y \ better D y).filter (· ≤ i)
def irregular (D : Data) (y : ℝ) (i : ℕ) :=
  ((level D y 2).filter (fun v => D.b v ≤ X y ∧ ¬regular D v)).filter (· ≤ i)
def stops (D : Data) (y : ℝ) (i : ℕ) := outside D y i ∪ irregular D y i
def free (D : Data) (y : ℝ) (l i : ℕ) := part D y l i \ stops D y i

lemma info (ha : a ∈ part D y l i) : a ∈ Icc 1 D.n ∧ X y/rho^l < D.b a ∧ a ≤ i ∧
    a ∉ better D y ∧ ∀ j ∈ better D y, a ∉ Ioo (prev (cuts D y) j) j := by
  obtain ⟨ha,hi⟩ := mem_filter.mp ha
  obtain ⟨ha,hb⟩ := mem_sdiff.mp ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  exact ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,hi,hb,he⟩

lemma threshold (hl : l ≤ 2) (y : ℝ) : X y/rho^2 ≤ X y/rho^l :=
  div_le_div_of_nonneg_left (exp_pos _).le (pow_pos Sharp.pos _)
    (pow_le_pow_right₀ (by linarith [rho_gt_two]) hl)

lemma properties (hl : l ≤ 2) (ha : a ∈ free D y l i) :
    a ∉ cuts D y ∧ D.b a ≤ X y ∧ regular D a := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp ha
  obtain ⟨hn,hb,hi,hg,_⟩ := info h
  have hc : a ∉ cuts D y := fun hc => h' (mem_union_left _
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,hg⟩,hi⟩))
  have hm := le_of_not_gt fun ht => hc (mem_filter.mpr ⟨hn,ht⟩)
  refine ⟨hc,hm,?_⟩
  by_contra hnr
  apply h'
  exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨hn,(threshold hl y).trans_lt hb⟩,hm,hnr⟩,hi⟩)

lemma noCut (hl : l ≤ 2) (ha : a ∈ free D y l i) (hb : b ∈ free D y l i)
    (he : prev (stops D y i) a = prev (stops D y i) b)
    (v : ℕ) (hv : v ∈ Icc a b) : v ∉ cuts D y := by
  intro hc
  have ia := info (mem_sdiff.mp ha).1
  have ib := info (mem_sdiff.mp hb).1
  have h₁ : a < v := lt_of_le_of_ne (mem_Icc.mp hv).1 (by
    intro h; subst v; exact (properties hl ha).1 hc)
  let q := nxt (cuts D y) D.n a
  have hq : q ∈ cuts D y := nxtMem (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).2) hc h₁
  have hqa : a < q := nxtGt _ (mem_Icc.mp ia.1).2
  have hqb : q ≤ b := (nxtLe hc h₁).trans (mem_Icc.mp hv).2
  have hq' : q < b := lt_of_le_of_ne hqb (by
    intro h; apply (properties hl hb).1; rw [← h];exact hq)
  have hprev : prev (cuts D y) q < a := by
    have h₀ := (mem_Icc.mp ia.1).1
    apply lt_of_le_of_lt _ (show a-1 < a by omega)
    unfold prev
    apply Finset.sup_le
    intro j hj
    obtain ⟨hm,ht⟩ := mem_filter.mp hj
    have hj' : j < a := by
      rcases lt_trichotomy j a with h|h|h
      · exact h
      · subst j; exact ((properties hl ha).1 hm).elim
      exact (ht.not_ge (nxtLe hm h)).elim
    exact Nat.le_sub_one_of_lt hj'
  have hnb : q ∉ better D y := fun h => ia.2.2.2.2 _ h (mem_Ioo.mpr ⟨hprev,hqa⟩)
  have hs : q ∈ stops D y i := mem_union_left _
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hq,hnb⟩,hqb.trans ib.2.2.1⟩)
  have ht := lePrev hs hq'
  rw [← he] at ht
  exact hqa.not_ge (ht.trans (prevLt _ (mem_Icc.mp ia.1).1).le)

lemma between (hl : l ≤ 2) (ha : a ∈ free D y l i) (hb : b ∈ free D y l i)
    (he : prev (stops D y i) a = prev (stops D y i) b)
    (v : ℕ) (hv : v ∈ Icc a b) (ht : X y/rho^l < D.b v) :
    v ∈ free D y l i ∧ prev (stops D y i) v = prev (stops D y i) a := by
  obtain ⟨hva,hvb⟩ := mem_Icc.mp hv
  have ia := info (mem_sdiff.mp ha).1
  have ib := info (mem_sdiff.mp hb).1
  have hn := (mem_Icc.mp ia.1).1
  have hnv : v ∈ Icc 1 D.n := mem_Icc.mpr ⟨hn.trans hva,hvb.trans (mem_Icc.mp ib.1).2⟩
  have hns : v ∉ stops D y i := by
    intro hs
    rcases hvb.eq_or_lt with h|h
    · subst v; exact (mem_sdiff.mp hb).2 hs
    have hq := lePrev hs h
    rw [← he] at hq
    exact hva.not_gt (hq.trans_lt (prevLt _ hn))
  have hvb' : v ∉ better D y := fun h => noCut hl ha hb he v hv (mem_filter.mp h).1
  refine ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr
    ⟨mem_filter.mpr ⟨hnv,ht⟩,?_⟩,hvb'⟩,hvb.trans ib.2.2.1⟩,hns⟩,?_⟩
  · intro j hj hu
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hu
    have hbj : b < j := lt_of_not_ge fun h =>
      noCut hl ha hb he j (mem_Icc.mpr ⟨hva.trans h₂.le,h⟩) (mem_filter.mp hj).1
    exact ib.2.2.2.2 j hj (mem_Ioo.mpr ⟨h₁.trans_le hvb,hbj⟩)
  have hm : Monotone (prev (stops D y i)) := by
    intro u w h
    unfold prev
    apply Finset.sup_le
    intro t ht
    exact lePrev (mem_filter.mp ht).1 ((mem_filter.mp ht).2.trans_le h)
  exact le_antisymm ((hm hvb).trans_eq he.symm) (hm hva)

end Runs

end
end Manuscript
