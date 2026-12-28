-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.Flow

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

def left (D : Data) (σ : ℕ) (x : ℝ) := (Icc 1 σ).filter fun j => X x ≤ D.b j
def right (D : Data) (σ : ℕ) (x : ℝ) := (Icc 1 σ).filter fun j => X x < D.b j
def active (D : Data) (σ : ℕ) (x : ℝ) (S : Finset ℕ) :=
  right D σ x ⊆ S ∧ S ⊆ left D σ x ∧
    ∀ i ∈ S, ∀ j ∈ Icc 1 i, D.b i = D.b j → j ∈ S
def moving (D : Data) (σ : ℕ) (x : ℝ) := variablePart D (right D σ x) x

lemma earliest (h : active D σ a S) (v' : ℕ) (hv : v' ∈ S) (hb : D.b v' < X b) :
    ∃ v, state D σ v S ∧ a ≤ log (D.b v) ∧ log (D.b v) < b ∧
      X (log (D.b v)) = D.b v ∧ active D σ (log (D.b v)) (S.erase v) := by
  obtain ⟨w,hw,hl⟩ := exists_min_image S D.b ⟨v',hv⟩
  obtain ⟨v,hh,hh'⟩ := exists_max_image (S.filter fun j => D.b w = D.b j) id
    ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨hm,he⟩ := mem_filter.mp hh
  rw [he] at hl
  have h₀ := (mem_filter.mp (h.2.1 hm)).2
  have hp := (exp_pos _).trans_le h₀
  have he' : X (log (D.b v)) = D.b v := exp_log hp
  refine ⟨v,⟨hm,?_⟩,(le_log_iff_exp_le hp).mpr h₀,
    (log_lt_iff_lt_exp hp).mpr ((hl _ hv).trans_lt hb),he',?_,?_,?_⟩
  · intro j
    constructor
    · intro hj
      refine ⟨(mem_filter.mp (h.2.1 hj)).1,?_⟩
      exact (hl _ hj).lt_or_eq.imp_right fun ht => ⟨ht,hh' _ (mem_filter.mpr ⟨hj,he.trans ht⟩)⟩
    rintro ⟨hj,ht|⟨ht,hj'⟩⟩
    · exact h.1 (mem_filter.mpr ⟨hj,h₀.trans_lt ht⟩)
    exact h.2.2 v hm j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,hj'⟩) ht
  · intro j hj
    obtain ⟨hi,ht⟩ := mem_filter.mp hj
    rw [he'] at ht
    exact mem_erase.mpr ⟨by intro e;subst j;exact lt_irrefl _ ht,
      h.1 (mem_filter.mpr ⟨hi,h₀.trans_lt ht⟩)⟩
  · intro j hj
    have hm' := (mem_erase.mp hj).2
    exact mem_filter.mpr ⟨(mem_filter.mp (h.2.1 hm')).1,he'.trans_le (hl j hm')⟩
  intro i hi j hj hij
  obtain ⟨hi₁,hi₂⟩ := mem_erase.mp hi
  refine mem_erase.mpr ⟨?_,h.2.2 i hi₂ j hj hij⟩
  intro e; subst j
  exact hi₁ (le_antisymm (hh' _ (mem_filter.mpr ⟨hi₂,he.trans hij.symm⟩)) (mem_Icc.mp hj).2)

end Upper

end
end Manuscript
