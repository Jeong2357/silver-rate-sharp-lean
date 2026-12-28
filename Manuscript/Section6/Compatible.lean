-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Splice

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Glue
variable {D : Data} {k j l m i u : ℕ} {a b c : Block}

variable {d : ℕ} {T : Space a.dim →ₗᵢ[ℝ] Space d} {V : Space b.dim →ₗᵢ[ℝ] Space d} {t : ℝ}

lemma crossBound {x y z w A B : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : z*w ≤ y^2*A+x^2*B) : x/y*(z*w/(x*y)) ≤ A+(x/y)^2*B := by
  field_simp
  linarith only [h]

lemma crossCopy (ha : a.ok D k j) (hb : b.ok D j l) (hf : fits k j l a b)
    (h : ∀ x y, ⟪T x,V y⟫_ℝ = ⟪x,a.x j⟫_ℝ*⟪y,b.x j⟫_ℝ/(‖a.x j‖*‖b.x j‖)) :
    cross (copy a T 1) (copy b V (‖a.x j‖/‖b.x j‖)) k j l := by
  have hp := norm_pos_iff.mpr ha.2.2.2.1
  have hq := norm_pos_iff.mpr hb.2.2.1
  intro i hi u hu
  rw [dualCopy,dualCopy]
  simp only [copy,one_smul,one_pow,one_mul,real_inner_smul_right,h]
  exact ⟨crossBound hp hq (hf i hi u hu).1,crossBound hp hq (hf i hi u hu).2⟩

lemma scaledFits (hf : fits j l m b c) (V : Space b.dim →ₗᵢ[ℝ] Space d) (t : ℝ) :
    fits j l m (copy b V t).bl c := by
  have ht : (copy c LinearIsometry.id 1).bl = c := by
    cases c; simp [copy,Patch.bl]
  have he := fitCopy hf V LinearIsometry.id t 1
  rwa [ht] at he

lemma nextFits {p q : Patch d} (hp : p.bl.ok D k j) (hq : q.bl.ok D j l)
    (hf : fits j l m q.bl c) (hc : c.ok D l m)
    (hz : ∀ i, ⟪p.z i,q.x l⟫_ℝ = 0 ∧ ⟪p.g i,q.x l⟫_ℝ = 0) :
    fits k l m (combined p q j) c := by
  intro i hi u hu
  obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
  rw [xRight p q hq.1.le]
  rcases lt_or_ge i j with h|h
  · obtain ⟨_,h₁,h₂,_⟩ := hp.2.2.2.2 i (mem_Ico.mpr ⟨hi₁,h⟩)
    obtain ⟨_,h₃,h₄,_⟩ := hc.2.2.2.2 u hu
    rw [dualLeft p q h]
    simp only [combined,if_pos h]
    change ⟪p.z i,q.x l⟫_ℝ * ⟪c.g u,c.x l⟫_ℝ ≤ ‖c.x l‖^2*p.q i+‖q.x l‖^2*c.dual u ∧
      ⟪p.g i,q.x l⟫_ℝ * ⟪c.z u,c.x l⟫_ℝ ≤ ‖c.x l‖^2*p.bl.dual i+‖q.x l‖^2*c.q u
    rw [(hz i).1,(hz i).2,zero_mul,zero_mul]
    exact ⟨add_nonneg (mul_nonneg (sq_nonneg _) h₁) (mul_nonneg (sq_nonneg _) h₄),
      add_nonneg (mul_nonneg (sq_nonneg _) h₂) (mul_nonneg (sq_nonneg _) h₃)⟩
  rw [dualRight p q h]
  simp only [combined,if_neg h.not_gt]
  exact hf i (mem_Ico.mpr ⟨h,hi₂⟩) u hu

end Glue

end
end Manuscript
