-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.KeptFee

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

def spent (D : Data) (y : ℝ) (T : Finset ℕ) (i : ℕ) :=
  let R := kept D y T i
  (∑ j ∈ R, fee D y (prev R j) j)+fee D y (R.sup id) i

def many (D : Data) (y : ℝ) (T : Finset ℕ) (i : ℕ) : ℕ :=
  let R := kept D y T i
  (R.filter fun j => long D y (Ioc (prev R j) j)).card +
    (if long D y (tailSet D y T i) then 1 else 0)+
    ((Icc 1 i).filter fun j => Y D y < D.b j).card

def budget (D : Data) (y : ℝ) (T : Finset ℕ) (i : ℕ) :=
  (many D y T i:ℝ)*log (Λ D y)+mu D y (Ioc 0 i)

lemma nextSum (hl : 2 ≤ Λ D y) (hp : 0 < Y D y) (hi : i ≤ D.n) :
    ∑ j ∈ kept D y T i, fee D y j (afterEnd D y T i j) ≤ spent D y T i := by
  let R := kept D y T i
  let S := R.filter fun j => nxt R D.n j ∈ R
  let U := R.filter fun j => nxt R D.n j ∉ R
  let f := fun j => fee D y j (afterEnd D y T i j)
  have hu : U ⊆ {R.sup id} := by
    intro j hj
    obtain ⟨hj,ht⟩ := mem_filter.mp hj
    exact mem_singleton.mpr (lastEq hi hj ht).symm
  have h₁ : ∑ j ∈ U, f j ≤ fee D y (R.sup id) i := by
    have he : ∑ j ∈ U, f j = ∑ j ∈ U, fee D y j i := by
      apply sum_congr rfl
      intro j hj
      exact congrArg (fee D y j) (if_neg (mem_filter.mp hj).2)
    rw [he]
    exact (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => feePos hl hp _ _)).trans_eq (sum_singleton ..)
  have h₂ : ∑ j ∈ S, f j ≤ ∑ u ∈ R, fee D y (prev R u) u := by
    let V := S.image (nxt R D.n)
    have hv : V ⊆ R := by
      intro u hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hj).2
    have he (j : ℕ) (hj : j ∈ S) : prev R (nxt R D.n j) = j :=
      prevNxt (mem_filter.mp hj).1 ((keptLe (mem_filter.mp hj).1).trans hi)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => feePos hl hp _ _))
    apply le_of_eq
    unfold V
    rw [sum_image (by
      intro j hj u hu hh
      exact (he j hj).symm.trans ((congrArg (prev R) hh).trans (he u hu)))]
    apply sum_congr rfl
    intro j hj
    rw [he j hj]
    exact congrArg (fee D y j) (if_pos (mem_filter.mp hj).2)
  rw [spent]
  exact (sum_filter_add_sum_filter_not R (fun j => nxt R D.n j ∈ R) f).symm.le.trans (add_le_add h₂ h₁)

lemma muDiff {k j : ℕ} (h : k ≤ j) :
    mu D y (Ioc k j) = mu D y (Ioc 0 j)-mu D y (Ioc 0 k) := by
  have hs : Ioc 0 k ∪ Ioc k j = Ioc 0 j := by ext; simp only [mem_union,mem_Ioc];omega
  have hd : Disjoint (Ioc 0 k) (Ioc k j) := by
    apply disjoint_left.mpr; intro x hx hy;exact (mem_Ioc.mp hy).1.not_ge (mem_Ioc.mp hx).2
  unfold mu
  rw [← hs,sum_union hd];ring

lemma spentExact (ha : admissibleT D y T) (i : ℕ) :
    spent D y T i + (((Icc 1 i).filter fun j => Y D y < D.b j).card:ℝ)*log (Λ D y) =
      budget D y T i := by
  let R := kept D y T i
  have he : (∑ j ∈ R, mu D y (Ioc (prev R j) j)) = mu D y (Ioc 0 (R.sup id)) := by
    have h₀ : mu D y (Ioc 0 0) = 0 := by simp [mu]
    have hu := sumDiff R i (fun j => mu D y (Ioc 0 j))
    rw [h₀,sub_zero] at hu
    apply Eq.trans _ hu
    apply sum_congr rfl
    intro j hj
    exact muDiff (prevLt _ (mem_Icc.mp (mem_filter.mp (ha.2 (keptSub _ _ _ _ hj))).1).1).le
  have ht : R.sup id ≤ i := Finset.sup_le fun _ hj => keptLe hj
  unfold spent fee budget many tailSet
  dsimp only
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,he,muDiff ht]
  push_cast
  split <;> push_cast <;> ring

end Chain

end
end Manuscript
