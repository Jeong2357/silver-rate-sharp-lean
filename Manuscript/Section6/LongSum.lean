-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.IntegralError
import Manuscript.Section4.Normalize

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {D : Data} {y A : ℝ}
def price (A b : ℝ) := log (1+|b|/A)
lemma priceNonneg (ha : 0 < A) (b : ℝ) : 0 ≤ price A b :=
  log_nonneg (le_add_of_nonneg_right (by positivity))

lemma productBound (J : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) :
    1 + ∑ j ∈ J, f j ≤ ∏ j ∈ J, (1+f j) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert a J ha ih =>
    rw [sum_insert ha,prod_insert ha]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one (hf a)))
    linarith [mul_nonneg (hf a) (sum_nonneg (s:=J) (fun i _ => hf i))]

def mid (D : Data) (y : ℝ) := X y*sqrt (Λ D y)
lemma midBounds (hl : 2 ≤ Λ D y) : 0 < mid D y ∧ mid D y ≤ Y D y := by
  have hx : 0 < X y := exp_pos _
  have hp : 0 < Λ D y := by linarith
  exact ⟨mul_pos hx (sqrt_pos.mpr hp),mul_le_mul_of_nonneg_left
    (by nlinarith [sq_sqrt hp.le]) hx.le⟩

lemma longPrice {J : Finset ℕ} (h : long D y J) (hl : 2 ≤ Λ D y) :
    log (Λ D y) ≤ 2 * ∑ v ∈ J, price (mid D y) (D.b v) := by
  have hp : 0 < Λ D y := by linarith
  have ha := (midBounds hl).1
  have ht := productBound J (fun v => |D.b v|/mid D y) (fun _ => by positivity)
  have hs : sqrt (Λ D y) ≤ ∑ v ∈ J, |D.b v|/mid D y := by
    rw [← sum_div,le_div_iff₀ ha,mid,mul_left_comm,← sq]
    rw [sq_sqrt hp.le]
    exact le_of_lt h
  have hg := log_le_log (sqrt_pos.mpr hp) (hs.trans ((le_add_of_nonneg_left zero_le_one).trans ht))
  rw [log_sqrt hp.le, log_prod (fun _ _ => by positivity)] at hg
  unfold price
  linarith

lemma longFamily {i : ℕ} (F : Finset (ℕ × ℕ)) (hl : 2 ≤ Λ D y)
    (hs : ∀ a ∈ F, a.1 < a.2 ∧ a.2 ≤ i ∧ long D y (Ioc a.1 a.2))
    (hd : ∀ a ∈ F, ∀ b ∈ F, a ≠ b → Disjoint (Ioc a.1 a.2) (Ioc b.1 b.2)) :
    (F.card:ℝ)*log (Λ D y) ≤ 2 * ∑ v ∈ Ioc 0 i, price (mid D y) (D.b v) := by
  let J := fun a : ℕ × ℕ => Ioc a.1 a.2
  have hh : (F : Set (ℕ × ℕ)).PairwiseDisjoint J := fun a ha b hb h => hd a ha b hb h
  have ht : F.biUnion J ⊆ Ioc 0 i := by
    intro v hv
    obtain ⟨a,ha,hva⟩ := mem_biUnion.mp hv
    have h := (hs a ha).2.1
    have := mem_Ioc.mp hva
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ _a ∈ F, log (Λ D y) := by simp
    _ ≤ ∑ a ∈ F, 2 * ∑ v ∈ J a, price (mid D y) (D.b v) :=
      sum_le_sum fun a ha => longPrice (hs a ha).2.2 hl
    _ ≤ _ := by
      rw [← mul_sum,← sum_biUnion hh]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg ht
        (fun _ _ _ => priceNonneg (midBounds hl).1 _)) (by norm_num)

lemma sumPrefixEq (D : Data) (f : ℝ → ℝ) (i : ℕ) (hi : i ≤ D.n) :
    ∑ v ∈ Ioc 0 i, f (D.b v) = (((List.ofFn D.h).take i).map f).sum := by
  induction i with
  | zero => simp
  | succ i ih =>
    have ht : i < (List.ofFn D.h).length := by simpa using hi
    rw [sum_Ioc_succ_top (Nat.zero_le _),ih (by omega),List.take_succ_eq_append_getElem ht]
    simp [Data.b,List.getElem?_eq_getElem ht]

lemma familyEstimate (F : ℕ → Finset (ℕ × ℕ)) (hl : 2 ≤ Λ D y) (hw : law D.w)
    (hs : ∀ i ≤ D.n, ∀ a ∈ F i, a.1 < a.2 ∧ a.2 ≤ i ∧ long D y (Ioc a.1 a.2))
    (hd : ∀ i ≤ D.n, ∀ a ∈ F i, ∀ b ∈ F i, a ≠ b →
        Disjoint (Ioc a.1 a.2) (Ioc b.1 b.2)) :
    D.avg (fun i => (F i).card * log (Λ D y) + mu D y (Ioc 0 i)) ≤
      3*prefixSum D.h D.w (price (mid D y)) + prefixSum D.h D.w (fun b => loss b (1/D.κ)) := by
  unfold Data.avg prefixSum expectation
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  dsimp only
  have hi : i.val ≤ D.n := by omega
  rw [← sumPrefixEq D _ i.val hi,← sumPrefixEq D _ i.val hi,mu,sum_add_distrib]
  obtain ⟨ha,ha'⟩ := midBounds hl
  have ht : ∑ v ∈ Ioc 0 i.val, log (1+|D.b v|/Y D y) ≤ ∑ v ∈ Ioc 0 i.val, price (mid D y) (D.b v) := by
    have hy := ha.trans_le ha'
    apply sum_le_sum
    intro v _
    exact log_le_log (by positivity) (add_le_add_right (div_le_div_of_nonneg_left
      (abs_nonneg _) ha ha') _)
  linarith [longFamily (F i.val) hl (hs i.val hi) (hd i.val hi)]

end
end Manuscript
