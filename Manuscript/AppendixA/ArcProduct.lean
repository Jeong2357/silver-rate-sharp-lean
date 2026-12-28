-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.Ray

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

theorem product : backProduct := by
  intro D y k j x g hr i u hki hi hu hs hn hk
  induction u, hi using Nat.le_induction with
  | base => simp
  | succ l hl ih =>
    have hh := hr.2.2 (l+1) (mem_Ioo.mpr ⟨by omega,hu⟩)
    rw [Nat.add_sub_cancel,hs l (mem_Ico.mpr ⟨hl,by omega⟩),planeGrad] at hh
    specialize ih (by omega) (fun v hv => hs v (Ico_subset_Ico_right (by omega) hv))
      (fun v hv => hn v (Ioc_subset_Ioc_right (by omega) hv))
    have he := hn (l+1) (mem_Ioc.mpr ⟨by omega,le_rfl⟩)
    have hn' : 1-D.b (l+1)/D.κ ≠ 0 := by
      rw [sub_ne_zero,ne_comm,ne_eq,div_eq_one_iff_eq hk.ne']
      exact he
    let a := 1-D.b (l+1)/D.κ
    let z := tip (Y D y)
    have ht : x (l+1)+(D.κ-1) • z = a • (x l+(D.κ-1) • z) := by
      rw [hh]
      unfold a z
      have he' : 1-1/D.κ = 1/D.κ*(D.κ-1) := by field_simp
      rw [he']
      module
    dsimp only at ih ⊢
    rw [prod_Ioc_succ_top hl,ih]
    let b := ∏ v ∈ Ioc i l, (1-D.b v/D.κ)⁻¹
    have ht' := congrArg (fun w : Plane => (b*a⁻¹) • w) ht
    rw [← mul_smul,show b*a⁻¹*a=b from inv_mul_cancel_right₀ hn' b] at ht'
    change b • x l + ((b-1)*(D.κ-1)) • z =
      (b*a⁻¹) • x (l+1) + ((b*a⁻¹-1)*(D.κ-1)) • z
    linear_combination (norm := module) -ht'

lemma betaBelow {κ b : ℝ} (hk : 1 ≤ κ) (_hb : 0 ≤ b) (hu : b ≤ 1)
    (hx : ∀ l, 0 ≤ x l) (hg : ∀ l, 0 ≤ g l)
    (hz : ∀ l, 0 ≤ (b • x + ((b-1)*(κ-1)) • g : Plane) l) :
    ‖b • x + ((b-1)*(κ-1)) • g‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [normSq,normSq]
  have h (l : Fin 2) : (b • x + ((b-1)*(κ-1)) • g : Plane) l ≤ x l := by
    change b*x l + ((b-1)*(κ-1))*g l ≤ x l
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (hg l))).trans
        (mul_le_of_le_one_left (hx l) hu)
  exact add_le_add (pow_le_pow_left₀ (hz _) (h _) 2) (pow_le_pow_left₀ (hz _) (h _) 2)

end Arc

end
end Manuscript
