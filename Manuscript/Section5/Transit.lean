-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.Events

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

open MeasureTheory
lemma solid (h : active D σ a S) (ha : a < b) (hle : ∀ i ∈ S, X b ≤ D.b i) :
    S = left D σ b := by
  ext i
  constructor
  · intro hi
    exact mem_filter.mpr ⟨(mem_filter.mp (h.2.1 hi)).1,hle i hi⟩
  intro hi
  obtain ⟨hi,hx⟩ := mem_filter.mp hi
  exact h.1 (mem_filter.mpr ⟨hi,(exp_lt_exp.mpr ha).trans_le hx⟩)

lemma travel (hk : 0 < D.κ) (ha : 8 ≤ a) (hab : a ≤ b)
    (h : active D σ a S) (hle : ∀ i ∈ S, X b ≤ D.b i) :
    IntervalIntegrable (moving D σ) volume a b ∧
    pot D S b-pot D S a+r*(∫ y in a..b, moving D σ y) ≤ 0 := by
  have he : variablePart D S =ᵐ[volume.restrict (Set.uIoc a b)] moving D σ := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne b)] with y hy hne
    have hs : S = right D σ y := by
      ext i
      constructor
      · intro hi
        exact mem_filter.mpr ⟨(mem_filter.mp (h.2.1 hi)).1,
          (exp_lt_exp.mpr (hy.2.lt_of_ne hne)).trans_le (hle i hi)⟩
      intro hi
      obtain ⟨hi,hi'⟩ := mem_filter.mp hi
      exact h.1 (mem_filter.mpr ⟨hi,(exp_lt_exp.mpr hy.1).trans hi'⟩)
    rw [moving,hs]
  obtain ⟨hi,hf⟩ := flow hk ha hab (S:=S) (fun i hi => (exp_pos _).trans_le (hle i hi))
  rw [intervalIntegral.integral_congr_ae_restrict he] at hf
  exact ⟨hi.congr_ae he,hf⟩

lemma telescope (hk : 0 < D.κ) (hs : σ ≤ D.n) (ha : 8 ≤ a) (hab : a < b)
    (h : active D σ a S) :
    IntervalIntegrable (moving D σ) volume a b ∧
    pot D (left D σ b) b-pot D S a+r*(∫ y in a..b, moving D σ y) ≤
      ∑ v ∈ S.filter (fun v => D.b v < X b), jump D v σ := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases he : ∀ i ∈ S, X b ≤ D.b i
    · have h₀ : S.filter (fun v => D.b v < X b) = ∅ :=
        filter_eq_empty_iff.mpr (fun i hi => (he i hi).not_gt)
      rw [h₀,sum_empty,← solid h hab he]
      exact travel hk ha hab.le h he
    push Not at he
    obtain ⟨v',hv',hh⟩ := he
    obtain ⟨v,hv,ht,ht',he',h'⟩ := earliest h v' hv' hh
    have hp := (exp_pos _).trans_eq he'
    have hl (i : ℕ) (hi : i ∈ S) : X (log (D.b v)) ≤ D.b i := by
      rw [he']
      exact (((hv.2 _).mp hi).2).elim LT.lt.le (fun hh => hh.1.le)
    obtain ⟨hi,hi'⟩ := travel hk ha ht h hl
    obtain ⟨hj,hj'⟩ := ih (S.erase v) (erase_ssubset hv.1) (ha.trans ht) ht' h'
    have hv₀ : v ∈ S.filter (fun v => D.b v < X b) :=
      mem_filter.mpr ⟨hv.1,(log_lt_iff_lt_exp hp).mp ht'⟩
    have hf : (S.filter (fun v => D.b v < X b)).erase v =
        (S.erase v).filter (fun v => D.b v < X b) := by ext; simp [and_assoc]
    refine ⟨hi.trans hj,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hi hj,
      ← add_sum_erase _ _ hv₀,hf]
    linarith only [hi',hj',jumpExact hs hv hp]

end Upper

end
end Manuscript
