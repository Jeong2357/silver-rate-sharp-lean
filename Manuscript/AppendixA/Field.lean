-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.Planar

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

open Filter Topology MeasureTheory
variable {κ a b c d t : ℝ} {u v : ℝ → Plane} {i : Fin 2}

def velocity (W κ : ℝ) (x : Plane) := planeGrad κ x (foot W x)
def path (W κ : ℝ) (u : ℝ → Plane) := ∀ t, HasDerivAt u (velocity W κ (u t)) t
def positive (x : Plane) := ∀ i, 0 < x i

lemma asGradient (hw : 1 < W) (κ : ℝ) :
    velocity W κ = Moreau.gradient κ (supportAdm hw) := by
  ext x : 1
  have h := footProj hw x
  have he : support W (x-foot W x) ≤ ⟪foot W x,x-foot W x⟫_ℝ := by
    apply csSup_le (show ((fun g => ⟪g,x-foot W x⟫_ℝ) '' K W).Nonempty from ⟨_,_,h.1,rfl⟩)
    rintro _ ⟨g,hg,rfl⟩
    exact (projection W hw x _ h).1 g hg
  have hs : Moreau.supports (support W) (x-foot W x) (foot W x) := by
    intro z
    rw [inner_sub_right]
    exact sub_le_sub (supportsAll hw h.1 z) he
  rw [Moreau.gradEq (supportAdm hw) (sub_add_cancel x (foot W x)).symm hs,velocity,planeGrad]
  module

lemma velLip (hw : 1 < W) (hk : 1 ≤ κ) : LipschitzWith 1 (velocity W κ) := by
  rw [asGradient hw]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one]
  exact Moreau.gradLipschitz (supportAdm hw) hk x y

lemma footLip (hw : 1 < W) : LipschitzWith 1 (foot W) := by
  have he : velocity W 0 = foot W := by ext x : 1; simp [velocity,planeGrad]
  rw [← he,asGradient hw]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul,Moreau.gradient,Moreau.gradient]
  simp only [div_zero,zero_smul,sub_zero,one_smul,zero_add]
  exact Moreau.lipschitz (Moreau.spec (supportAdm hw) x) (Moreau.spec (supportAdm hw) y)

lemma coordVel (W κ : ℝ) (x : Plane) (i : Fin 2) :
    velocity W κ x i = (1/κ)*x i+(1-1/κ)*foot W x i := rfl

lemma velBounds (hw : 1 < W) (hk : 1 ≤ κ) (hx : positive x) (i : Fin 2) :
    0 < velocity W κ x i ∧ velocity W κ x i ≤ x i := by
  have hf := (projection W hw x _ (footProj hw x)).2 (fun j => (hx j).le)
  rw [coordVel]
  have hp := one_div_pos.mpr (zero_lt_one.trans_le hk)
  have hq := Moreau.coeff hk
  exact ⟨add_pos_of_pos_of_nonneg (mul_pos hp (hx i)) (mul_nonneg hq (hf.1 i).1),
    by linarith [mul_le_mul_of_nonneg_left (hf.1 i).2 hq]⟩

lemma coordDiff (hu : path W κ u) (i : Fin 2) (t : ℝ) :
    HasDerivAt (fun z => u z i) (velocity W κ (u t) i) t :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t (hu t)

end Arc

end
end Manuscript
