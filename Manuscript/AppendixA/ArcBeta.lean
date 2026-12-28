-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.PeakSum
import Manuscript.Section7.BackwardUpper
import Manuscript.AppendixA.PlanarRun

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

variable {D : Data} {y B M : ℝ} {k i j u : ℕ}

def factor (D : Data) (i u : ℕ) := ∏ w ∈ Ioc i u, (1-D.b w/D.κ)⁻¹

lemma peakUpper (D : Data) (hu : u ∈ Ico i j) :
    ∑ w ∈ Ioc i u, D.b w ≤ peak D i j := by
  have h (v : ℕ) : (⨆ _ : v ∈ Ico i j, ∑ w ∈ Ioc i v, D.b w) ≤ sumPos D i j := by
    by_cases hv : v ∈ Ico i j
    · simpa [hv] using sumRange D hv
    simpa [hv] using posSum D i j
  apply le_ciSup_of_le (f:=fun v => ⨆ _ : v ∈ Ico i j, ∑ w ∈ Ioc i v, D.b w)
    ⟨_,by rintro _ ⟨v,rfl⟩; exact h v⟩ u
  simp [hu]

lemma betaLog (hk : 0 < D.κ) (hh : 2*Y D y ≤ D.κ) (hs : ¬long D y (Ioo k j))
    (hi : i ∈ Ico k j) (hu : u ∈ Ico i j) :
    0 < factor D i u ∧ D.κ*log (factor D i u) ≤ peak D i j+(Y D y)^2/D.κ := by
  have hs' : Ioc i u ⊆ Ioo k j := fun v hv =>
    mem_Ioo.mpr ⟨(mem_Ico.mp hi).1.trans_lt (mem_Ioc.mp hv).1,
      (mem_Ioc.mp hv).2.trans_lt (mem_Ico.mp hu).2⟩
  have h (v : ℕ) (hv : v ∈ Ioc i u) : |D.b v/D.κ| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hk,div_le_iff₀ hk]
    linarith [shortBound hs (hs' hv)]
  have hp (v : ℕ) (hv : v ∈ Ioc i u) : 0 < (1-D.b v/D.κ)⁻¹ :=
    inv_pos.mpr (by linarith [(abs_le.mp (h v hv)).2])
  have hl := (sum_le_sum_of_subset_of_nonneg hs' (fun v _ _ => abs_nonneg (D.b v))).trans
    (le_of_not_gt hs)
  have h₂ : ∑ v ∈ Ioc i u, D.b v^2 ≤ (Y D y)^2 := by
    have ht := sum_sq_le_sq_sum_of_nonneg (s:=Ioc i u) (fun v _ => abs_nonneg (D.b v))
    simp only [sq_abs] at ht
    exact ht.trans (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hl _)
  refine ⟨prod_pos hp,?_⟩
  rw [factor,log_prod (fun v hv => (hp v hv).ne'),mul_comm,← le_div_iff₀ hk]
  simp only [log_inv]
  refine (sum_le_sum (s:=Ioc i u) (fun v hv => Back.logQuadratic _ (h v hv))).trans ?_
  simp only [sum_add_distrib,div_pow,←sum_div,add_div]
  rw [show (Y D y)^2/D.κ/D.κ = (Y D y)^2/D.κ^2 by ring]
  exact add_le_add (div_le_div_of_nonneg_right (peakUpper D hu) hk.le)
    (div_le_div_of_nonneg_right h₂ (sq_nonneg _))

lemma shortPeak (hs : ¬long D y (Ioo k j)) (hi : i ∈ Ico k j) :
    peak D i j ≤ Y D y := by
  apply (peakRange D (mem_Ico.mp hi).2).2.trans
  apply (sum_le_sum (s:=Ioo i j) (fun w _ =>
    max_le (le_abs_self (D.b w)) (abs_nonneg _))).trans
  exact (sum_le_sum_of_subset_of_nonneg (Ioo_subset_Ioo (mem_Ico.mp hi).1 le_rfl)
    (fun _ _ _ => abs_nonneg _)).trans (le_of_not_gt hs)

end Arc

end
end Manuscript
