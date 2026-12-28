-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.Transit

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open MeasureTheory
variable {D : Data} {f g : ℕ → ℝ} {a b B M : ℝ}

lemma avgMono (hw : law D.w) (h : ∀ i ≤ D.n, f i ≤ g i) : D.avg f ≤ D.avg g :=
  by unfold Data.avg expectation; apply sum_le_sum;intro i _;exact mul_le_mul_of_nonneg_left (h i.val (Nat.le_of_lt_succ i.isLt)) (hw.1 i)
lemma avgConst (hw : law D.w) (z : ℝ) : D.avg (fun _ => z) = z := by
  rw [Data.avg,expectation,← sum_mul,hw.2,one_mul]
lemma avgSum (D : Data) (f g : ℕ → ℝ) :
    D.avg (fun i => f i+g i) = D.avg f + D.avg g := by
  simp only [Data.avg,expectation,mul_add,sum_add_distrib]
lemma avgDiff (D : Data) (f g : ℕ → ℝ) :
    D.avg (fun i => f i-g i) = D.avg f - D.avg g := by
  simp only [Data.avg,expectation,mul_sub,sum_sub_distrib]
lemma avgMul (D : Data) (z : ℝ) (f : ℕ → ℝ) :
    D.avg (fun i => z*f i) = z*D.avg f := by
  rw [Data.avg,Data.avg,expectation,expectation,mul_sum]
  apply sum_congr rfl
  intro i _
  ring
lemma avgIntegral (D : Data) (f : ℕ → ℝ → ℝ)
    (h : ∀ i ≤ D.n, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun y => D.avg (fun i => f i y)) volume a b ∧
    (∫ y in a..b, D.avg fun i => f i y) = D.avg (fun i => ∫ y in a..b, f i y) := by
  have hh (i : Time D.n) (_ : i ∈ univ) := (h i.val (Nat.le_of_lt_succ i.isLt)).const_mul (D.w i)
  unfold Data.avg expectation
  constructor
  · simpa only [sum_fn] using! IntervalIntegrable.sum univ hh
  rw [intervalIntegral.integral_finsetSum hh]
  simp only [intervalIntegral.integral_const_mul]

namespace Upper
variable {σ j : ℕ}
lemma rightActive (D : Data) (σ : ℕ) (a : ℝ) : active D σ a (right D σ a) := by
  refine ⟨Subset.rfl,fun _ hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.le⟩,?_⟩
  intro i hi j hj he
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hj).1,
    (mem_Icc.mp hj).2.trans (mem_Icc.mp (mem_filter.mp hi).1).2⟩,(mem_filter.mp hi).2.trans_eq he⟩

lemma rightCuts (D : Data) (hs : σ ≤ D.n) (a : ℝ) :
    (cuts D a).filter (· ≤ σ) = right D σ a := by
  ext i
  simp only [cuts,right,mem_filter,mem_Icc]
  grind
lemma rightPrev (hs : σ ≤ D.n) (hj : j ∈ right D σ a) :
    prev (cuts D a) j = prev (right D σ a) j := by
  have hi := (mem_Icc.mp (mem_filter.mp hj).1).2
  rw [← rightCuts D hs]
  unfold prev
  congr 1
  ext
  simp only [mem_filter]
  grind

lemma fEq (D : Data) (a : ℝ) : F D a = D.avg (fun σ => moving D σ a) := by
  unfold F moving variablePart
  rw [avgMul]
  congr 1
  all_goals
    unfold Data.avg expectation factor
    apply sum_congr rfl
    intro i _
    have hi := Nat.le_of_lt_succ i.isLt
    dsimp only
    rw [rightCuts D hi]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [rightPrev hi hj]

lemma uEq (D : Data) (a : ℝ) : U D a = D.avg (fun σ => base D (right D σ a)) := by
  unfold U base
  rw [avgMul]
  congr 1
  unfold Data.avg expectation
  apply sum_congr rfl
  intro i _
  have hi := Nat.le_of_lt_succ i.isLt
  dsimp only
  rw [rightCuts D hi]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [rightPrev hi hj]

lemma fInt (hk : 0 < D.κ) (ha : 8 ≤ a) (hab : a < b) :
    IntervalIntegrable (F D) volume a b ∧
    (∫ y in a..b, F D y) = D.avg (fun i => ∫ y in a..b, moving D i y) := by
  rw [show F D = _ from funext (fEq D)]
  exact avgIntegral D (moving D) (fun i hi => (telescope hk hi ha hab (rightActive D i a)).1)

end Upper

end
end Manuscript
