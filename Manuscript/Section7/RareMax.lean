-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.RiskInt

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma basePos (D : Data) (hy : 1 ≤ y) : 0 < base D y :=
  div_pos (rpow_pos_of_pos (exp_pos _) _) (zero_lt_one.trans_le hy)

lemma intBase (D : Data) (hs : 4 ≤ s) (ht : s ≤ t) :
    (∫ y in s..t, base D y) ≤ 4*base D t := by
  let g := fun y => 4*base D y*(r-1/y)
  have hh := baseCont D (by linarith : 1 ≤ s) ht
  have he (y : ℝ) (hy : y ∈ Set.uIcc s t) : 0 < y := by
    rw [Set.uIcc_of_le ht] at hy
    linarith [hy.1]
  have hi : IntervalIntegrable g volume s t :=
    ((continuousOn_const.mul hh).mul (continuousOn_const.sub
      (continuousOn_const.div continuousOn_id (fun y hy => (he y hy).ne')))).intervalIntegrable
  have hd (y : ℝ) (hy : y ∈ Set.uIcc s t) : HasDerivAt (fun y => 4*base D y) (g y) y := by
    have h := (((hasDerivAt_exp y).rpow_const (p:=r) (Or.inl (exp_pos y).ne')).div
      (hasDerivAt_id' y) (he y hy).ne').const_mul 4
    convert h using 1 <;> try rfl
    unfold g base X
    rw [rpow_sub_one (exp_pos _).ne']
    have := he y hy
    have := exp_pos y
    field_simp
    <;> ring
  have hu : (∫ y in s..t, base D y) ≤ ∫ y in s..t, g y := by
    apply intervalIntegral.integral_mono_on ht hh.intervalIntegrable hi
    intro y hy
    have hp := basePos D (by linarith [hy.1] : 1 ≤ y)
    have h₁ : 1/y ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) (hs.trans hy.1)
    unfold g
    nlinarith [r_bounds.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi] at hu
  linarith [basePos D (by linarith : 1 ≤ s)]

lemma maxLow (hs : 1 ≤ s) (he : ∃ y ∈ Set.Icc s t, low y ≤ x) :
    ∃ b ∈ Set.Icc s t, low b ≤ x ∧ ∀ y ∈ Set.Icc s t, low y ≤ x → y ≤ b := by
  have hl : ContinuousOn low (Set.Icc s t) := by
    unfold low margin X
    exact continuous_exp.continuousOn.mul (continuousOn_id.rpow_const (fun y hy =>
      Or.inl (zero_lt_one.trans_le (hs.trans hy.1)).ne'))
  have hc : IsCompact {y ∈ Set.Icc s t | low y ≤ x} :=
    isCompact_Icc.of_isClosed_subset (hl.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a:=x))) (fun _ h => h.1)
  obtain ⟨b,hb,h⟩ := hc.exists_isMaxOn (by obtain ⟨y,hy,h⟩ := he;exact ⟨y,hy,h⟩) continuousOn_id
  exact ⟨b,hb.1,hb.2,fun _ hy hh => h ⟨hy,hh⟩⟩

lemma rareInt (D : Data) (v : ℕ) (hs : 1 ≤ s) (ht : s ≤ t) :
    IntervalIntegrable (fun y => base D y*rareStep D y v) volume s t := by
  have hl : Measurable low := by unfold low X margin;fun_prop
  have h : MeasurableSet {y | low y ≤ D.b v ∧ ¬regular D v} :=
    (measurableSet_le hl measurable_const).inter (fixed _)
  exact (eventInt _ h s t).continuousOn_mul (baseCont D hs ht)

lemma boundedRare (D : Data) (v : ℕ) (hs : 4 ≤ s) (hb : b ∈ Set.Icc s t)
    (hu : ∀ y ∈ Set.Icc s t, low y ≤ D.b v → y ≤ b) :
    (∫ y in s..t, base D y*rareStep D y v) ≤ 4*base D b := by
  apply le_trans _ (intBase D hs hb.1)
  rw [← intervalIntegral.integral_indicator hb]
  have ht := hb.1.trans hb.2
  have h₁ : 1 ≤ s := by linarith
  have he : IntervalIntegrable (fun y => {x | x ≤ b}.indicator (base D) y) volume s t := by
    have h := (eventInt (fun y => y ≤ b) measurableSet_Iic s t).continuousOn_mul (baseCont D h₁ ht)
    simpa [Set.indicator,mul_ite] using h
  apply intervalIntegral.integral_mono_on ht (rareInt D v h₁ ht) he
  intro y hy
  have hp := basePos D (h₁.trans hy.1)
  simp only [rareStep,Set.indicator,Set.mem_setOf_eq]
  split_ifs <;> first | linarith | grind

end Few

end
end Manuscript
