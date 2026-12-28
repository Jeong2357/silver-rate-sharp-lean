-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.Prior

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

def risk (t : ℕ × ℕ) := (1:ℝ)+t.2+log ((t.1:ℝ)+2)

lemma reuse {B M : ℝ} (hd : D.std B M) (tag : ℕ → ℕ × ℕ) (cost : ℕ → ℝ)
    (h : ∀ σ ≤ D.n, ∃ v : Trial 1 (1/D.κ), v.o = 0 ∧ v.x ≠ 0 ∧
      ∀ i ≤ σ, tag σ = tag i → 0 < length D v i ∧ cost i = log (length D v i / ‖v.x‖)) :
    D.avg cost ≤ D.avg (fun i => risk (tag i)) := by
  let R := (Icc 0 D.n).image tag
  have h₁ (t : R) : ∃ v : Trial 1 (1/D.κ), v.o = 0 ∧ v.x ≠ 0 ∧
      ∀ i ≤ D.n, tag i = t.val → 0 < length D v i ∧ cost i = log (length D v i / ‖v.x‖) := by
    obtain ⟨a,ha,ha'⟩ := mem_image.mp t.property
    let S := (Icc 0 D.n).filter fun i => tag i = t.val
    have hn : S.Nonempty := ⟨a,mem_filter.mpr ⟨ha,ha'⟩⟩
    let σ := S.max' hn
    obtain ⟨hσ,he⟩ := mem_filter.mp (S.max'_mem hn)
    obtain ⟨v,ho,hx,hv⟩ := h σ (mem_Icc.mp hσ).2
    refine ⟨v,ho,hx,fun i hi ht => hv i ?_ (he.trans ht.symm)⟩
    exact le_max' S i (mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _,hi⟩,ht⟩)
  choose z hz using h₁
  let e := R.equivFin
  let u := fun i => z (e.symm i)
  let t := fun i => prior (e.symm i).val
  let a := fun i : Time D.n => (⟨tag i.val,mem_image.mpr
    ⟨i.val,mem_Icc.mpr ⟨Nat.zero_le _,Nat.le_of_lt_succ i.isLt⟩,rfl⟩⟩ : R)
  let pick := fun i => e (a i)
  have ht : ∑ i, t i ≤ 1 := by
    have he := e.symm.sum_comp (fun i => prior i.val)
    rw [show ∑ i, t i = ∑ i : R, prior i.val from he]
    simpa using (show ∑ i ∈ R.attach, prior i.val ≤ 1 by rw [sum_attach];exact priorSum R)
  have h₂ (i : Time D.n) : 0 < relative D.h (u (pick i)) i ∧
      cost i.val = log (relative D.h (u (pick i)) i) := by
    have hh := (hz (a i)).2.2 i.val (Nat.le_of_lt_succ i.isLt) rfl
    simp only [u,pick,Equiv.symm_apply_apply]
    exact ⟨div_pos hh.1 (norm_pos_iff.mpr (hz (a i)).2.1),hh.2⟩
  have hw := hd.2.2.2.2.2.1
  rcases several _ hd.1.le _ _ _ hw R.card u t
    (fun i => ⟨(hz _).1,(hz _).2.1⟩) (fun _ => priorPos _) ht pick with ⟨i,_,h₀⟩|hu
  · exact ((h₂ i).1.ne' h₀).elim
  unfold Data.avg expectation
  unfold expectation at hu
  simp_rw [(h₂ _).2]
  apply hu.trans
  rw [sum_div]
  apply sum_le_sum
  intro i _
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw.1.1 i)
  simp only [t,pick,Equiv.symm_apply_apply]
  exact priorLog _

end Chain

end
end Manuscript
