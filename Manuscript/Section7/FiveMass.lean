-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveTable

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma initialNext (h : precise D y A a) (v : Fin 5) :
    a.nextV v a.u.k = ![a.u.j,a.u.b,a.u.a,a.u.b,a.u.a] v := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h.1.1.1
  let T := insert a.u.j (subsets a.u v)
  let w := ![a.u.j,a.u.b,a.u.a,a.u.b,a.u.a] v
  have hm : w ∈ T := by fin_cases v <;> simp [w,T,subsets]
  have hl : a.u.k < w := by fin_cases v <;> simp [w] <;> omega
  have hs : ∀ i ∈ T, w ≤ i ∧ i ≤ a.u.j := by
    intro i
    fin_cases v <;> simp [T,w,subsets] <;> omega
  exact le_antisymm (nxtLe hm hl) (hs _ (nxtMem (fun i hi => (hs _ hi).2) hm hl)).1

lemma center (h : precise D y A a) :
    let u := a.u
    let b := D.b u.b
    let S := sumPos D u.k u.j
    X y/2 ≤ S ∧
    |S-rho^2*b| ≤ 2*δ y*X y ∧
    |sumPos D u.k u.b-rho*b| ≤ δ y*X y ∧
    |sumPos D u.k u.a-b| ≤ 20*δ y*X y := by
  obtain ⟨hx,hb,h₁,_,h₂⟩ := pivotCost h (i:=a.u.b) (by simp)
  obtain ⟨_,_,hd,_,hr,hu⟩ := eSmall h
  obtain ⟨_,_,h₃,_,_,h₄,h₅,_⟩ := h.2.1
  rw [h₄,h₅] at h₂
  rw [h₄] at h₁
  have ht := mul_le_mul hr hb (by linarith) hd.le
  have he := (Geometry.small h.2.2.1)
  have h₆ : |sumPos D a.u.k a.u.j-rho^2*D.b a.u.b| ≤ 2*δ y*X y :=
    h₂.trans (by linarith)
  refine ⟨?_,h₆,h₁.trans ht,?_⟩
  · have hρ : 4 ≤ rho^2 := by nlinarith [rho_gt_two]
    have hl := (abs_le.mp h₆).1
    linarith only [mul_le_mul_of_nonneg_right hρ (show 0 ≤ D.b a.u.b by linarith),
      mul_le_mul_of_nonneg_right he.2.2.2 (show 0 ≤ X y by linarith),hx,hu,hl]
  apply (h₃ (a.u.k,a.u.a) (by simp [Split.intervals])).1.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le he.1 (by norm_num))
    (by norm_num)) hb (by linarith) (by positivity)

lemma absIdeal (h : precise D y A a) (v : Fin 5) :
    let S := sumPos D a.u.k a.u.j
    |sumPos D a.u.k (a.nextV v a.u.k)* |ideal 0 v| - S| ≤ 130*δ y*X y := by
  dsimp only
  obtain ⟨_,hs,hb,ha⟩ := center h
  have hr : 0 < rho := by linarith [rho_gt_two]
  have hu : rho^2 ≤ 6 := by nlinarith [rho_sq]
  have hx := (eSmall h).2.2.2.1
  have h₁ := mul_le_mul (show |rho| ≤ 3 by rw [abs_of_pos hr];nlinarith)
    hb (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (show |rho^2| ≤ 6 by rw [abs_of_nonneg (sq_nonneg rho)];exact hu)
    ha (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at h₁ h₂
  rw [abs_le] at hs
  rw [initialNext h]
  fin_cases v <;> simp [ideal,abs_of_pos hr,abs_le] <;> (try constructor) <;> linarith

end SeqFive

end
end Manuscript
