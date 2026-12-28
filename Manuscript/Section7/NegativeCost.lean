-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Crossing

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Level
open SeqFive
variable {D : Data} {y t B M C₁ c₁ C A : ℝ} {i j k l : ℕ} {T : Finset ℕ}

def negatives (D : Data) (y : ℝ) :=
  (cuts D y).filter (fun j => preGood D y j ∧ ¬good D y j)
def bonus (c₁ y : ℝ) (l : ℕ) := if l = 0 then c₁*margin y else 0

lemma negativeEvent (hj : j ∈ negatives D y) :
    negEvent D y (prev (cuts D y) j) j := by
  obtain ⟨hj,hp,hn⟩ := mem_filter.mp hj
  have h : ¬G4 D y (prev (cuts D y) j) j := fun hg => hn ⟨hj,hp,hg⟩
  unfold G4 at h
  push Not at h
  obtain ⟨w,hw,ha,hb⟩ := h
  exact ⟨w,hw,lt_min ha hb⟩

lemma negSub (hl : l ≤ 2) : negatives D y ⊆ outside D y l := by
  intro j hj
  obtain ⟨hj,_,hn⟩ := mem_filter.mp hj
  exact mem_sdiff.mpr ⟨(partAdmit D y hl).1 hj,fun h => hn (mem_filter.mp h).2.1⟩

lemma termBonus (hp : 0 < y) (hc : 0 < C₁) (hq : 0 < c₁)
    (hs : ∀ j ∈ negatives D y, sumPos D (prev (cuts D y) j) j ≤ 6*X y)
    (hl : l ≤ 2) (hj : j ∈ outside D y l) :
    summand D y l j + (if j ∈ negatives D y then bonus c₁ y l else 0) ≤
    tau D y C₁ c₁ (prev (partitionCuts D y l) j) j + C₁/y := by
  rw [summand,← outsidePrev hj hl]
  have hr := termLe (D:=D) (k:=prev (level D y l) j) (j:=j) hp hc hq
  by_cases hn : j ∈ negatives D y
  · rw [if_pos hn,bonus]
    split
    · subst l
      have he : level D y 0 = cuts D y := by simp [level,cuts]
      rw [he,tau,if_pos ⟨hs j hn,negativeEvent hn⟩,term,margin]
      linarith [div_pos hc hp]
    simpa using hr
  rw [if_neg hn,add_zero]
  exact hr

lemma ordinaryCost (hp : 0 < y) (hc : 0 < C₁) (hq : 0 < c₁)
    (hs : ∀ j ∈ negatives D y, sumPos D (prev (cuts D y) j) j ≤ 6*X y)
    (hl : l ≤ 2) (i : ℕ) :
    (∑ v ∈ (outside D y l).filter (· ≤ i), summand D y l v) +
      bonus c₁ y l*((negatives D y).filter (· ≤ i)).card ≤
      simple D y C₁ c₁ l i + C₁/y*((outside D y l).filter (· ≤ i)).card := by
  have h := sum_le_sum (s:=(outside D y l).filter (· ≤ i)) fun j hj =>
    termBonus hp hc hq hs hl (mem_filter.mp hj).1
  have he : ((outside D y l).filter (· ≤ i)).filter (· ∈ negatives D y) =
      (negatives D y).filter (· ≤ i) := by
    ext j
    simp only [mem_filter]
    exact ⟨fun q => ⟨q.2,q.1.2⟩,fun q => ⟨⟨negSub hl q.1,q.2⟩,q.1⟩⟩
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,he,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,mul_comm _ (bonus ..),mul_comm _ (C₁/y)] at h
  exact h

end Level

end
end Manuscript
