-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.SilverGeometry

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Geometry
variable {D : Data} {y : ℝ} {k j a b v : ℕ}

def edges (D : Data) (a b : ℕ) :=
  ∀ i ∈ Ioo a b, (a ≠ 0 → D.b i ≤ D.b a) ∧ D.b i < D.b b

def top (D : Data) (a b v : ℕ) :=
  v ∈ Ioo a b ∧ (∀ i ∈ Ioo a b, D.b i ≤ D.b v) ∧
    ∀ i ∈ Ioo a b, i < v → D.b i < D.b v

lemma limits (he : edges D a b) (hb : b ≤ D.n) (hv : top D a b v) :
    before D v = a ∧ afterCut D v = b := by
  obtain ⟨hav,hvb⟩ := mem_Ioo.mp hv.1
  have ht := he v hv.1
  constructor
  · apply le_antisymm
    · unfold before prev
      apply Finset.sup_le
      intro i hi
      obtain ⟨hi,hiv⟩ := mem_filter.mp hi
      exact le_of_not_gt (fun h => (mem_filter.mp hi).2.not_gt
        (hv.2.2 i (mem_Ioo.mpr ⟨h,hiv.trans hvb⟩) hiv))
    by_cases h : a = 0
    · simp [h]
    exact lePrev (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ht.1 h⟩) hav
  have hu : afterCut D v ≤ b :=
    nxtLe (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hb⟩,ht.2⟩) hvb
  have hg := after_gt (D:=D) (hvb.le.trans hb)
  exact le_antisymm hu (le_of_not_gt fun h =>
    (next_val (hu.trans hb)).not_ge (hv.2.1 _ (mem_Ioo.mpr ⟨hav.trans hg,h⟩)))

lemma childEdges (he : edges D a b) (hv : top D a b v) :
    edges D a v ∧ edges D v b := by
  obtain ⟨hav,hvb⟩ := mem_Ioo.mp hv.1
  constructor
  · intro i hi
    obtain ⟨hai,hiv⟩ := mem_Ioo.mp hi
    have h := mem_Ioo.mpr ⟨hai,hiv.trans hvb⟩
    exact ⟨(he _ h).1,hv.2.2 _ h hiv⟩
  intro i hi
  obtain ⟨hvi,hib⟩ := mem_Ioo.mp hi
  have h := mem_Ioo.mpr ⟨hav.trans hvi,hib⟩
  exact ⟨fun _ => hv.2.1 _ h,(he _ h).2⟩

lemma largePeak (h₂ : G2 D y k j) (ha : k ≤ a) (hb : b ≤ j)
    (hs : δ y*X y < sumPos D a b) (hy : 1 ≤ y) :
    ∃ v ∈ Ioo a b, X y*margin y < D.b v := by
  by_contra! hn
  apply hs.not_ge
  apply le_trans _ h₂
  let U := (Ioo a b).filter fun i => 0 < D.b i
  have hu : sumPos D a b = ∑ i ∈ U, D.b i := by
    unfold U sumPos
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    next h => exact max_eq_left h.le
    next h => exact max_eq_right (not_lt.mp h)
  rw [hu]
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨hm,hp⟩ := mem_filter.mp hi
    obtain ⟨h₁,h₃⟩ := mem_Ioo.mp hm
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨ha.trans_lt h₁,h₃.trans_le hb⟩,hp,hn i hm⟩
  exact fun _ hm _ => (mem_filter.mp hm).2.1.le

def peakInfo (D : Data) (y : ℝ) (a b v : ℕ) :=
  top D a b v ∧ before D v = a ∧ afterCut D v = b ∧
  0 < D.b v ∧ margin y < |y - log (D.b v)| ∧
  |sumPos D a v-rho*D.b v| ≤ err y * D.b v ∧
  |sumPos D v b-rho*D.b v| ≤ err y * D.b v ∧
  |sumPos D a b-rho^2*D.b v| ≤ 2*err y * D.b v

lemma pick (h₂ : G2 D y k j) (h₃ : G3 D y k j) (hj : j ≤ D.n)
    (ha : k ≤ a) (hb : b ≤ j) (hs : δ y*X y < sumPos D a b)
    (hy : 1 ≤ y) (he : edges D a b) : ∃ v, peakInfo D y a b v := by
  obtain ⟨i,hi,hi'⟩ := largePeak h₂ ha hb hs hy
  obtain ⟨v,hv,hmax,hmin⟩ := Runs.earliest (show (Ioo a b).Nonempty from ⟨i,hi⟩) D.b
  have htop : top D a b v := ⟨hv,hmax,hmin⟩
  obtain ⟨h₁,h₄⟩ := limits he (hb.trans hj) htop
  obtain ⟨h₅,h₆⟩ := mem_Ioo.mp hv
  have hlarge := hi'.trans_le (hmax i hi)
  obtain ⟨hr,hg⟩ := h₃ v (mem_Icc.mpr ⟨by omega,by omega⟩) hlarge
  have hh := balance hy (mem_Icc.mpr ⟨by omega,by omega⟩) hlarge hr
  rw [balanced,h₁,h₄] at hh
  exact ⟨v,htop,h₁,h₄,hr.1,hg,hh⟩

lemma cutMember (hj : j ∈ cuts D y) (hk : k = prev (cuts D y) j) (hn : k ≠ 0) :
    k ∈ cuts D y := by
  have he : ((cuts D y).filter (· < j)).Nonempty := by
    by_contra h
    simp [hk,prev,not_nonempty_iff_eq_empty.mp h] at hn
  obtain ⟨v,hv,heq⟩ := exists_mem_eq_sup _ he id
  rw [hk,prev,heq]
  exact (mem_filter.mp hv).1

lemma inside (hj : j ∈ cuts D y) (hk : k = prev (cuts D y) j) :
    ∀ i ∈ Ioo k j, D.b i ≤ X y := by
  intro i hi
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hi
  have hn := (mem_Icc.mp (mem_filter.mp hj).1).2
  by_contra! h
  have ht : i ∈ cuts D y := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,h⟩
  exact h₁.not_ge ((lePrev ht h₂).trans_eq hk.symm)

lemma edgeMass (hj : j ∈ cuts D y) (hk : k = prev (cuts D y) j)
    (h₃ : G3 D y k j) (hy : (1000:ℝ)^50 ≤ y) :
    edges D k j ∧ ∃ w : ℝ, (1+margin y)*X y < w ∧
      |sumPos D k j-rho*w| ≤ err y*w := by
  have hx : 0 < X y := exp_pos _
  obtain ⟨h₀,_,hm,_⟩ := small hy
  obtain ⟨hjn,hjb⟩ := mem_filter.mp hj
  obtain ⟨hj₀,hj₁⟩ := mem_Icc.mp hjn
  have hkj := hk.trans_lt (prevLt _ hj₀)
  have hX : X y*margin y ≤ X y := mul_le_of_le_one_right hx.le (by linarith)
  have he : edges D k j := fun i hi =>
    ⟨fun hn => (inside hj hk i hi).trans (mem_filter.mp (cutMember hj hk hn)).2.le,
      (inside hj hk i hi).trans_lt hjb⟩
  refine ⟨he,?_⟩
  by_cases h : k=0 ∨ D.b j ≤ D.b k
  · have hr := h₃ j (mem_Icc.mpr ⟨hkj.le,le_rfl⟩) (hX.trans_lt hjb)
    have hb := (balance h₀ hjn (hX.trans_lt hjb) hr.1).1
    have hpre : before D j = k := by
      apply le_antisymm
      · unfold before prev
        apply Finset.sup_le
        intro v hv
        obtain ⟨hv,ht⟩ := mem_filter.mp hv
        exact le_of_not_gt fun h' => (mem_filter.mp hv).2.not_gt
          (he v (mem_Ioo.mpr ⟨h',ht⟩)).2
      rcases h with h|h
      · rw [h];exact Nat.zero_le _
      by_cases hn : k=0
      · rw [hn];exact Nat.zero_le _
      exact lePrev (mem_filter.mpr ⟨(mem_filter.mp (cutMember hj hk hn)).1,h⟩) hkj
    rw [hpre] at hb
    exact ⟨_,sepLower hjb hr.2,hb⟩
  obtain ⟨hn,hb⟩ := not_or.mp h
  obtain ⟨hkn,hkb⟩ := mem_filter.mp (cutMember hj hk hn)
  have hr := h₃ k (mem_Icc.mpr ⟨le_rfl,hkj.le⟩) (hX.trans_lt hkb)
  have ht := (balance h₀ hkn (hX.trans_lt hkb) hr.1).2.1
  have hu : afterCut D k ≤ j := nxtLe (mem_filter.mpr ⟨hjn,lt_of_not_ge hb⟩) hkj
  have heq := le_antisymm hu (le_of_not_gt fun h' =>
    (next_val (hu.trans hj₁)).not_ge ((inside hj hk _ (mem_Ioo.mpr
      ⟨after_gt (hkj.le.trans hj₁),h'⟩)).trans hkb.le))
  rw [heq] at ht
  exact ⟨_,sepLower hkb hr.2,ht⟩
end Geometry

end
end Manuscript
