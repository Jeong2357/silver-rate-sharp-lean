-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveCases

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma mulErr {x z u v U Z ε η : ℝ} (hx : |x-u| ≤ ε) (hz : |z-v| ≤ η)
    (hu : |u| ≤ U) (hv : |z| ≤ Z) : |x*z-u*v| ≤ ε*Z + U*η := by
  rw [show x*z-u*v = (x-u)*z + u*(z-v) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hx hv (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hu hz (abs_nonneg _) ((abs_nonneg _).trans hu))

lemma table (h : precise D y A a) (l : Fin 4) (v : Fin 5) :
    |a.G D l v - ideal l v| ≤ 300*e A y := by
  obtain ⟨he,he',_⟩ := eSmall h
  have hf := factorCases h v
  have hs := approxSize a.u v
  have hx (i : ℕ) : |a.factor D v i| ≤ 4 := by
    have h₁ := abs_le.mp (hf i)
    have h₂ := abs_le.mp (hs i)
    rw [abs_le]; constructor <;> linarith
  have h₁ := mulErr (hf a.u.b) (hf a.u.c) (hs a.u.b) (hx a.u.c)
  have h₂ := mulErr (hf a.u.a) h₁ (hs a.u.a)
    (show |a.factor D v a.u.b*a.factor D v a.u.c| ≤ 16 by
      rw [abs_mul];exact (mul_le_mul (hx _) (hx _) (abs_nonneg _) (by norm_num)).trans (by norm_num))
  rw [← approxIdeal h.1.1.1 v l]
  fin_cases l
  · exact h₂.trans (by linarith)
  · exact h₁.trans (by linarith)
  · exact (hf a.u.c).trans (by linarith)
  change |(1:ℝ)-1| ≤ _
  rw [sub_self,abs_zero]
  positivity

lemma idealSize (l : Fin 4) (v : Fin 5) : |ideal l v| ≤ 6 := by
  have hr : rho^2 ≤ 6 := by nlinarith [rho_sq]
  have hu : rho ≤ 3 := by nlinarith
  fin_cases l <;> fin_cases v <;> simp [ideal,abs_le] <;> (try constructor) <;> linarith [rho_gt_two]

end SeqFive

end
end Manuscript
