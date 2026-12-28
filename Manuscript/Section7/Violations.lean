-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.CutCharge

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

def cap (y : ℝ) := (δ y)^((-1:ℝ)/2)*X y
def low (y : ℝ) := X y*margin y
def rareStep (D : Data) (y : ℝ) (v : ℕ) : ℝ :=
  if low y ≤ D.b v ∧ ¬regular D v then 1 else 0
def closeStep (D : Data) (y : ℝ) (v : ℕ) : ℝ :=
  if 0 < D.b v ∧ |y-log (D.b v)| ≤ margin y then 1 else 0
def fee (D : Data) (y : ℝ) (v : ℕ) :=
  tagCount (D.b v) (cap y) + rareStep D y v + closeStep D y v
def clip (D : Data) (y : ℝ) (v : ℕ) := min (max (D.b v) 0) (low y) / (δ y*X y)
def longSet (D : Data) (y : ℝ) := (cuts D y).filter fun j => long D y (interior D y j)

lemma sizes (hy : 1 ≤ y) : 0 < X y ∧ 0 < δ y ∧ 0 < low y ∧ 0 < cap y := by
  have hp := zero_lt_one.trans_le hy
  have hx : 0 < X y := exp_pos _
  unfold cap low δ margin
  exact ⟨hx,by positivity,by positivity,by positivity⟩

lemma feePos (D : Data) (y : ℝ) (j : ℕ) : 0 ≤ fee D y j := by
  unfold fee tagCount rareStep closeStep
  split_ifs <;> norm_num

lemma feeZero (D : Data) (hy : 1 ≤ y) : fee D y 0 = 0 := by
  obtain ⟨_,_,ha,hb⟩ := sizes hy
  simp [fee,Data.b,tagCount,rareStep,closeStep,ha.not_ge,hb.not_ge]

lemma clipPos (D : Data) (hy : 1 ≤ y) (j : ℕ) : 0 ≤ clip D y j := by
  obtain ⟨hx,hp,ha,_⟩ := sizes hy
  exact div_nonneg (le_min (le_max_right _ _) ha.le) (mul_pos hp hx).le

lemma smallFee (hf : fee D y j < 1) (hy : 1 ≤ y) :
    D.b j ≤ cap y ∧ (low y < D.b j → regular D j ∧ margin y < |y-log (D.b j)|) := by
  obtain ⟨_,_,ha,_⟩ := sizes hy
  unfold fee tagCount rareStep closeStep at hf
  split_ifs at hf <;> norm_num at hf
  all_goals grind

lemma cutPrice (hy : 1 ≤ y) (hj : j ∈ cuts D y) :
    (if ¬preGood D y j then (1:ℝ) else 0) ≤
      (if long D y (interior D y j) then (1:ℝ) else 0) + fee D y (prev (cuts D y) j) +
        (∑ v ∈ interior D y j, fee D y v) + ∑ v ∈ interior D y j, clip D y v := by
  have hf := feePos D y (prev (cuts D y) j)
  have hg := sum_nonneg (s:=interior D y j) (fun v _ => feePos D y v)
  have hc := sum_nonneg (s:=interior D y j) (fun v _ => clipPos D hy v)
  split_ifs with h h' <;> try linarith
  by_contra! hl
  have hv (v : ℕ) (hv : v ∈ Icc (prev (cuts D y) j) j) : fee D y v < 1 := by
    rcases (mem_Icc.mp hv).1.eq_or_lt with he|he
    · rw [← he];linarith
    have hm : v ∈ interior D y j := mem_Ioc.mpr ⟨he,(mem_Icc.mp hv).2⟩
    linarith [single_le_sum (f:=fee D y) (fun i _ => feePos D y i) hm]
  apply h
  have hj' := prevLt (cuts D y) (mem_Icc.mp (mem_filter.mp hj).1).1
  refine ⟨⟨by assumption,fun _ => (smallFee (by linarith : fee D y (prev (cuts D y) j) < 1) hy).1,
    (smallFee (hv _ (mem_Icc.mpr ⟨hj'.le,le_rfl⟩)) hy).1⟩,?_,
    fun v h => (smallFee (hv v h) hy).2⟩
  unfold G2
  obtain ⟨hx,hp,_⟩ := sizes hy
  rw [← div_le_one (mul_pos hp hx),sum_div]
  apply le_trans _ (show (∑ v ∈ interior D y j, clip D y v) ≤ 1 by linarith)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=clip D y)
    ((filter_subset (fun v => 0 < D.b v ∧ D.b v ≤ X y*margin y) (Ioo (prev (cuts D y) j) j)).trans Ioo_subset_Ioc_self) (fun v _ _ => clipPos D hy v))
  apply sum_le_sum
  intro v hh
  obtain ⟨_,hp',hh⟩ := mem_filter.mp hh
  rw [clip,low,max_eq_left hp'.le,min_eq_left hh]

end Few

end
end Manuscript
