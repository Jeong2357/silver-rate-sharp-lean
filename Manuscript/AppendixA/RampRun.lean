-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.RampCost

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Ramp
variable {W H ζ κ h : ℝ} {D : Data} {y : ℝ} {k j i : ℕ}

def start (κ h ζ : ℝ) := 1+(h-1+ζ)/(1-h/κ)
lemma startBounds (hh : 4 ≤ h) (hb : h ≤ W) (hk : 8*W ≤ κ) (hz : |ζ| ≤ h/4) :
    h/2+1 ≤ start κ h ζ ∧ start κ h ζ ≤ 3*W := by
  obtain ⟨ha,ha'⟩ := abs_le.mp hz
  have hp : 0 < κ := by linarith
  have hr : h/κ ≤ 1/8 := (div_le_iff₀ hp).mpr (by linarith)
  have hs : 0 < 1-h/κ := by linarith
  have hl := div_nonneg (by linarith : 0 ≤ h) hp.le
  unfold start
  constructor
  · rw [← sub_le_iff_le_add',le_div_iff₀ hs]
    nlinarith
  rw [← le_sub_iff_add_le',div_le_iff₀ hs]
  nlinarith

def run (D : Data) (y : ℝ) (k j : ℕ) (ζ : ℝ) (v : ℕ → ℝ) :=
  v (j-1) = start D.κ (D.b j) ζ ∧
  (∀ i ∈ Ico k j, 0 < v i) ∧
  ∀ i ∈ Ico k (j-1), step (Y D y) (D.b j/2) D.κ (D.b (i+1)) (v i) = v (i+1)

lemma build {B M : ℝ} (hd : D.std B M) (hy : 0 < Y D y) (hk : 8*Y D y ≤ D.κ)
    (hh : 4 ≤ D.b j) (hb : D.b j ≤ Y D y) (hz : |ζ| ≤ D.b j/4)
    (hkj : k < j) (hj : j ≤ D.n) : ∃ v, run D y k j ζ v := by
  have h : k ≤ j-1 := by omega
  induction h using Nat.decreasingInduction with
  | self =>
    refine ⟨fun _ => start D.κ (D.b j) ζ,rfl,fun _ _ => ?_,?_⟩
    · linarith [(startBounds hh hb hk hz).1]
    simp
  | of_succ a ha ih =>
    obtain ⟨v,h₁,h₂,h₃⟩ := ih (by omega)
    obtain ⟨x,hx,he⟩ := preimage hy (by linarith : 0 < D.b j/2) (by linarith) hd.1
      (nonHit hd (i:=a+1) (mem_Icc.mpr ⟨by omega,by omega⟩))
      (h₂ (a+1) (mem_Ico.mpr ⟨le_rfl,by omega⟩))
    refine ⟨fun i => if i=a then x else v i,by simp [show j-1 ≠ a by omega,h₁],?_,?_⟩
    · intro i hi
      have := mem_Ico.mp hi
      dsimp
      split
      · exact hx
      exact h₂ i (mem_Ico.mpr ⟨by omega,by omega⟩)
    intro i hi
    have := mem_Ico.mp hi
    dsimp
    rw [if_neg (by omega : i+1 ≠ a)]
    split
    · subst i; exact he
    exact h₃ i (mem_Ico.mpr ⟨by omega,by omega⟩)

lemma runBounds {B M : ℝ} (hd : D.std B M) (hy : 0 < Y D y) (hk : 8*Y D y ≤ D.κ)
    (hh : 4 ≤ D.b j) (hb : D.b j ≤ Y D y) (hz : |ζ| ≤ D.b j/4)
    (hj : j ≤ D.n) {v : ℕ → ℝ} (hr : run D y k j ζ v) (hi : i ∈ Ico k j) :
    let m := mu D y (Ioc i j)
    v i+Y D y ≤ 4*Y D y*exp m ∧ D.b j/2 ≤ exp m*min (D.b j/2) (v i) := by
  dsimp only
  have hi' := mem_Ico.mp hi
  have h : i ≤ j-1 := by omega
  induction h using Nat.decreasingInduction with
  | self =>
    have h₁ := one_le_exp_iff.mpr (muNonneg hy (Ioc (j-1) j))
    obtain ⟨hs,hb'⟩ := startBounds hh hb hk hz
    rw [hr.1,min_eq_left (by linarith : D.b j/2 ≤ start D.κ (D.b j) ζ)]
    constructor <;> nlinarith
  | of_succ a ha ih =>
    have hm : a+1 ∈ Ico k j := mem_Ico.mpr ⟨by omega,by omega⟩
    obtain ⟨h₁,h₂⟩ := ih hm (mem_Ico.mp hm)
    have he := hr.2.2 a (mem_Ico.mpr ⟨by omega,by omega⟩)
    have h₃ := upper hy (by linarith : 0 < D.b j/2) (by linarith) hd.1
      (nonHit hd (i:=a+1) (mem_Icc.mpr ⟨by omega,by omega⟩)) (hr.2.1 a hi).le (hr.2.1 _ hm).le he
    have h₄ := lower hy (by linarith : 0 < D.b j/2) (by linarith) hd.1 (by linarith)
      (hr.2.1 a hi).le he
    have h₅ : mu D y (Ioc a j) = cost (Y D y) D.κ (D.b (a+1)) + mu D y (Ioc (a+1) j) := by
      have h₆ : Ioc a j = insert (a+1) (Ioc (a+1) j) := by ext; simp; omega
      unfold mu; rw [h₆,sum_insert (by simp)]; rfl
    rw [h₅,exp_add]
    constructor
    · exact h₃.trans ((mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans_eq (by ring))
    exact h₂.trans ((mul_le_mul_of_nonneg_left h₄ (exp_pos _).le).trans_eq (by ring))
end Ramp

end
end Manuscript
