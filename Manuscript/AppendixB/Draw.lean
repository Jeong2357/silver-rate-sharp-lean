-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Gluing
import Manuscript.AppendixB.Rank

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Chain
variable {D : Data} {σ j i a : ℕ} {R : Finset ℕ} {b : ℕ → Block} {y : ℝ} {T : Finset ℕ}

def drawn (D : Data) (v : Trial 1 (1/D.κ)) (b : Block) (k j : ℕ) :=
  ∃ t > (0:ℝ), ∃ T : Space b.dim →ₗᵢ[ℝ] Space v.d, ∀ i ∈ Icc k j,
    iterate D.h v.g v.x i = t • T (b.x i)

def blocks (R : Finset ℕ) (σ : ℕ) (b : ℕ → Block) (D : Data) (i : ℕ) :=
  if i < R.card then b (site R σ (i+1)) else tailBlock D (R.sup id)

lemma lastStep (R : Finset ℕ) (σ : ℕ) : site R σ (R.card+1) = σ := by
  rw [site,dif_neg (lt_irrefl _)]

lemma draw {B M : ℝ} (hd : D.std B M) (hσ : σ ≤ D.n) (hR : ∀ j ∈ R, j ≤ σ)
    (hb : ∀ j ∈ R, (b j).ok D (prev R j) j ∧ (b j).turn (prev R j) j)
    (hn : ∀ j ∈ R, let u := nxt R D.n j
      (u ∈ R → fits (prev R j) j u (b j) (b u)) ∧
      (u ∉ R → j < σ → fits (prev R j) j σ (b j) (tailBlock D j))) :
    ∃ v : Trial 1 (1/D.κ), v.o = 0 ∧ v.x ≠ 0 ∧
      (∀ j ∈ R, drawn D v (b j) (prev R j) j) ∧
      (R.sup id < σ → drawn D v (tailBlock D (R.sup id)) (R.sup id) σ) := by
  let m := if R.sup id < σ then R.card+1 else R.card
  have hm : R.card ≤ m ∧ m ≤ R.card+1 := by unfold m;split <;> omega
  have ht : R.sup id ≤ σ := Finset.sup_le hR
  have h₀ : R.card < m ↔ R.sup id < σ := by unfold m;split <;> omega
  have hend : site R σ m = σ := by
    unfold m
    split
    · exact lastStep R σ
    rw [rankEnd];omega
  have h₁ (a : ℕ) (ha : a < m) :
      (blocks R σ b D a).ok D (site R σ a) (site R σ (a+1)) := by
    unfold blocks
    split
    next hi =>
      rw [← rankPrev σ hi]
      exact (hb _ (rankMem _ hi)).1
    next hi =>
      have he : a = R.card := by omega
      subst a
      rw [lastStep,rankEnd]
      exact tailOk hd (h₀.mp ha) hσ
  have h₂ (a : ℕ) (ha : a+1 < m) :
      (blocks R σ b D a).turn (site R σ a) (site R σ (a+1)) ∧
      fits (site R σ a) (site R σ (a+1)) (site R σ (a+2)) (blocks R σ b D a)
        (blocks R σ b D (a+1)) := by
    have hi : a < R.card := by omega
    have hj := rankMem σ hi
    have hj' := hn _ hj
    rw [← rankPrev σ hi,blocks,if_pos hi]
    refine ⟨(hb _ hj).2,?_⟩
    by_cases hh : a+1 < R.card
    · have he := rankNext (D:=D) (fun j h => (hR j h).trans hσ) σ hh
      dsimp only at hj'
      rw [he] at hj'
      rw [blocks,if_pos hh]
      exact hj'.1 (rankMem σ hh)
    have he : a+1 = R.card := by omega
    rw [blocks,if_neg hh,show a+2 = R.card+1 by omega,lastStep,he,rankEnd]
    rw [he,rankEnd] at hj' hj
    apply hj'.2 _ (h₀.mp (by omega))
    intro hc
    have hu := nxtGt R (ht.trans hσ)
    exact hu.not_ge (le_sup (f:=id) hc)
  by_cases hm0 : m = 0
  · have hR0 := Finset.card_eq_zero.mp (show R.card = 0 by omega)
    let v := Reduction.toTrial (Reduction.quadraticInstance D.κ 1
      ((div_le_one (zero_lt_one.trans hd.1)).mpr hd.1.le) zero_le_one le_rfl)
    refine ⟨v,rfl,?_,by simp [hR0],fun h => False.elim (by have := h₀.mpr h;omega)⟩
    change (EuclideanSpace.single 0 1 : Space 0) ≠ 0
    exact norm_ne_zero_iff.mp (by simp)
  obtain ⟨v,ho,hx,hv⟩ := Glue.gluing D hd.1.le m (site R σ) (blocks R σ b D)
    (by omega) rfl (hend.trans_le hσ) h₁ h₂
  refine ⟨v,ho,hx,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,rfl⟩ := findRank σ hj
    have he : drawn D v (blocks R σ b D i) (site R σ i) (site R σ (i+1)) := hv i (hi.trans_le hm.1)
    rwa [blocks,if_pos hi,← rankPrev σ hi] at he
  intro h
  have he : drawn D v (blocks R σ b D R.card) (site R σ R.card) (site R σ (R.card+1)) :=
    hv R.card (h₀.mpr h)
  rwa [blocks,if_neg (lt_irrefl _),lastStep,rankEnd] at he

end Chain

end
end Manuscript
