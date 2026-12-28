-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Borel

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma eventInt (p : ℝ → Prop) [DecidablePred p] (h : MeasurableSet { y | p y }) (a b : ℝ) :
    IntervalIntegrable (fun y => if p y then (1:ℝ) else 0) volume a b := by
  apply (intervalIntegrable_const (c:=(1:ℝ))).mono_fun'
    (Measurable.ite h measurable_const measurable_const).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun y => by dsimp only; split <;> simp

lemma cardInt (D : Data) (S : Finset ℕ) (p : ℝ → ℕ → Prop) [∀ y, DecidablePred (p y)]
    (h : ∀ i, MeasurableSet { y | p y i }) (a b : ℝ) :
    IntervalIntegrable (fun y => ecount D (S.filter (p y))) volume a b := by
  apply (avgIntegral D (fun i y => (((S.filter (p y)).filter (· ≤ i)).card:ℝ)) _).1
  intro i _
  simp only [filter_filter,← sum_boole]
  simpa only [sum_fn] using! IntervalIntegrable.sum S fun v _ => eventInt (fun y => p y v ∧ v ≤ i) ((h v).inter (fixed (v ≤ i))) a b

lemma baseCont (D : Data) (ha : 1 ≤ a) (hb : a ≤ b) :
    ContinuousOn (base D) (Set.uIcc a b) := by
  rw [Set.uIcc_of_le hb]
  exact (show Continuous (fun y => X y ^ r) by
    unfold X;exact Real.continuous_exp.rpow_const (fun y => Or.inl (exp_pos y).ne')).continuousOn.div
      continuousOn_id (fun y hy => (zero_lt_one.trans_le (ha.trans hy.1)).ne')

lemma riskInt (D : Data) (ha : 1 ≤ a) (hb : a ≤ b) :
    IntervalIntegrable (risk D) volume a b := by
  have h₁ : IntervalIntegrable (fun y =>
      ecount D ((cuts D y).filter fun j => ¬preGood D y j)) volume a b := by
    unfold cuts
    simp only [filter_filter]
    apply cardInt
    intro i
    exact (measurableSet_lt (show Measurable X by unfold X;fun_prop)
      measurable_const).inter (preBorel D i).compl
  have h₂ : IntervalIntegrable (fun y => ecount D (secondary D y)) volume a b := by
    unfold secondary level
    simp only [filter_filter]
    apply cardInt
    intro i
    have hx : Measurable X := by unfold X;fun_prop
    exact (measurableSet_lt (hx.div_const _) measurable_const).inter
      ((measurableSet_le measurable_const hx).inter (fixed _))
  have he : risk D = fun y => missed D y*base D y := by
    ext y;rw [risk,base];ring
  rw [he]
  exact (h₁.add h₂).mul_continuousOn (baseCont D ha hb)

lemma riskPos (hd : D.std B M) (hy : 1 ≤ y) : 0 ≤ risk D y :=
  div_nonneg (mul_nonneg (rpow_pos_of_pos (exp_pos _) _).le
    (add_nonneg (Level.countPositive hd _) (Level.countPositive hd _))) (by linarith)

end Few

end
end Manuscript
