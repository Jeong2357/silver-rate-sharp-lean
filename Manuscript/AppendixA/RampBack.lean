-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.Ramp

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Ramp
variable {W H x t κ h : ℝ}

def dir (κ h : ℝ) : ℝ := if h < κ then 1 else -1
lemma dabs (κ h : ℝ) : |dir κ h| = 1 := by unfold dir; split <;> simp

lemma factor (hk : 0 < κ) (h : ℝ) :
    dir κ h * (1-h/κ) = |1-h/κ| := by
  unfold dir
  split
  · rename_i ht
    rw [abs_of_pos (sub_pos.mpr ((div_lt_one hk).mpr ht)),one_mul]
  · rename_i ht
    rw [abs_of_nonpos (sub_nonpos.mpr ((one_le_div hk).mpr (le_of_not_gt ht))),neg_one_mul]

def step (W H κ h x : ℝ) :=
  dir κ h*((1-h)*g W H x+(1-h/κ)*z W H x)
lemma stepEq (hk : 0 < κ) (W H h x : ℝ) :
    step W H κ h x = |1-h/κ| *x-dir κ h*h*(1-1/κ)*g W H x := by
  unfold step z
  rw [← factor hk]
  ring

lemma preimage (hw : 0 < W) (hh : 0 < H) (hb : H ≤ W) (hk : 1 < κ)
    (hn : 1-h/κ ≠ 0) (ht : 0 < t) : ∃ x > 0, step W H κ h x = t := by
  have hk' : 0 < κ := by linarith
  have hc : Continuous (step W H κ h) := by unfold step z g a; fun_prop
  have hz : step W H κ h 0 = 0 := by
    rw [stepEq hk', (small hw hh hh.le hb).2]
    simp
  let b := max (H+1) ((t+dir κ h*h*(1-1/κ))/|1-h/κ|)
  have hb' : H+1 ≤ b := le_max_left _ _
  have htb : t ≤ step W H κ h b := by
    rw [stepEq hk',large hw hh hb hb',mul_one]
    have hq := (div_le_iff₀ (abs_pos.mpr hn)).mp
      (show (t+dir κ h*h*(1-1/κ))/|1-h/κ| ≤ b from le_max_right _ _)
    linarith
  obtain ⟨x,⟨hx,_⟩,he⟩ := intermediate_value_Icc (by linarith : 0 ≤ b) hc.continuousOn
    (show t ∈ Set.Icc _ _ from ⟨hz.trans_le ht.le,htb⟩)
  exact ⟨x,lt_of_le_of_ne hx (fun h => by subst x; linarith),he⟩

def orient (D : Data) (i j : ℕ) := ∏ l ∈ Ioo i j, dir D.κ (D.b l)

lemma orientAbs (D : Data) (i j : ℕ) : |orient D i j| = 1 := by
  unfold orient
  rw [abs_prod]
  simp [dabs]

lemma orientPos {D : Data} {k i j : ℕ} (hi : k ≤ i)
    (h : ∀ l ∈ Ioc k j, D.b l < D.κ) : orient D i j = 1 := by
  apply prod_eq_one
  intro l hl
  obtain ⟨_,_⟩ := mem_Ioo.mp hl
  exact if_pos (h l (mem_Ioc.mpr ⟨by omega,by omega⟩))

lemma orientEq (D : Data) {i j : ℕ} (hi : i+1 < j) :
    orient D i j = dir D.κ (D.b (i+1))*orient D (i+1) j := by
  have h : Ioo i j = insert (i+1) (Ioo (i+1) j) := by ext; simp; omega
  unfold orient
  rw [h,prod_insert (by simp)]
end Ramp

end
end Manuscript
