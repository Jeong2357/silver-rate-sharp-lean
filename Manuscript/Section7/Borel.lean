-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FewCost

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma fixed (p : Prop) : MeasurableSet { _y : ℝ | p } := by
  by_cases hp : p <;> simp [hp]

lemma every {α : Type} [Countable α] {p : ℝ → α → Prop}
    (h : ∀ i, MeasurableSet { y | p y i }) : MeasurableSet { y | ∀ i, p y i } := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

lemma casesOf {α : Type} [Countable α] {f : ℝ → α} {p : ℝ → α → Prop}
    (h : ∀ i, MeasurableSet { y | f y = i }) (g : ∀ i, MeasurableSet { y | p y i }) :
    MeasurableSet { y | p y (f y) } := by
  have he : {y | p y (f y)} = {y | ∀ i, f y = i → p y i} := by ext;simp
  rw [he]
  exact every fun i => (h i).imp (g i)

lemma cutsBorel (D : Data) (S : Finset ℕ) : MeasurableSet { y | cuts D y = S } := by
  simp only [Finset.ext_iff,cuts,mem_filter]
  apply every
  intro i
  exact ((fixed _).inter (measurableSet_lt (show Measurable X by unfold X;fun_prop) measurable_const)).iff (fixed _)

lemma preBorel (D : Data) (j : ℕ) : MeasurableSet {y | preGood D y j} := by
  apply casesOf (f:=cuts D) (p:=fun y S =>
    G1 D y (prev S j) j ∧ G2 D y (prev S j) j ∧ G3 D y (prev S j) j) (cutsBorel D)
  intro S
  let k := prev S j
  have h₁ : MeasurableSet { y | G1 D y k j } := by
    have hm : Measurable cap := by unfold cap δ X;fun_prop
    have hn : Measurable (Y D) := by unfold Y Λ X; fun_prop
    exact (measurableSet_lt hn measurable_const).compl.inter
      (((fixed _).imp (measurableSet_le measurable_const hm)).inter
        (measurableSet_le measurable_const hm))
  have h₂ : MeasurableSet { y | G2 D y k j } := by
    unfold G2
    simp only [sum_filter]
    apply measurableSet_le _ (by unfold δ X;fun_prop)
    apply Finset.measurable_fun_sum
    intro v _
    exact Measurable.ite ((fixed _).inter (measurableSet_le measurable_const
      (show Measurable (fun y => X y*margin y) by unfold X margin;fun_prop))) measurable_const measurable_const
  have h₃ : MeasurableSet { y | G3 D y k j } := by
    unfold G3
    apply every
    intro v
    exact (fixed _).imp ((measurableSet_lt (by unfold X margin;fun_prop) measurable_const).imp
      ((fixed _).inter (measurableSet_lt (show Measurable margin by unfold margin;fun_prop) (show Measurable (fun y : ℝ => |y-log (D.b v)|) by fun_prop))))
  exact h₁.inter (h₂.inter h₃)

end Few

end
end Manuscript
