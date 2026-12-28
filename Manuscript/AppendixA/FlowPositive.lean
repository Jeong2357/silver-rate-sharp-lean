-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.Field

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

lemma coordLe (hw : 1 < W) (hx : 0 ≤ x i) (h : proj W x g) : g i ≤ x i := by
  by_contra! ht
  let w := Function.update (fun l => g l) i (x i)
  let z : Plane := WithLp.toLp 2 w
  have hz : z ∈ K W := by
    apply down hw h.1
    intro l
    change 0 ≤ w l ∧ w l ≤ g l
    by_cases he : l = i
    · subst l; simp [w,hx,ht.le]
    simp [w,he,nonneg h.1]
  have hu := (supportIff h.1).mp h z hz
  rw [dot] at hu
  fin_cases i <;> simp [z,w,PiLp.sub_apply] at hu ht <;> nlinarith

lemma integratingFactor (hu : path W κ u) (i : Fin 2) (a t : ℝ) :
    HasDerivAt (fun z => exp (-a*z)*u z i)
      (exp (-a*t)*(velocity W κ (u t) i-a*u t i)) t := by
  convert! (((hasDerivAt_id' t).const_mul (-a)).exp.mul (coordDiff hu i t)) using 1 <;> ring

lemma increasingFactor (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (i : Fin 2) :
    Monotone (fun t => exp (-(1/κ)*t)*u t i) := by
  apply monotone_of_hasDerivAt_nonneg (integratingFactor hu i _)
  intro t
  dsimp only [Pi.zero_apply]
  rw [coordVel]
  apply mul_nonneg (exp_pos _).le
  linarith [mul_nonneg (Moreau.coeff hk) (nonneg (footProj hw (u t)).1 i)]

lemma staysPositive (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0))
    (t : ℝ) : positive (u t) := by
  intro i
  have hm := increasingFactor hw hk hu i
  have hp := h₀ i
  rcases le_total 0 t with h|h
  · have h₁ := hm h
    simp only [mul_zero,exp_zero,one_mul] at h₁
    exact pos_of_mul_pos_right (hp.trans_le h₁) (exp_pos _).le
  by_contra! hn
  have hc : Continuous (fun z => u z i) := continuous_iff_continuousAt.mpr
    (fun z => (coordDiff hu i z).continuousAt)
  obtain ⟨b,hb,he⟩ := intermediate_value_Icc h hc.continuousOn (show (0:ℝ) ∈
    Set.Icc (u t i) (u 0 i) from ⟨hn,hp.le⟩)
  change u b i = 0 at he
  have ha : AntitoneOn (fun z => exp (-(1:ℝ)*z)*u z i) (Set.Icc b 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..)
    · exact fun z _ => (integratingFactor hu i _ z).continuousAt.continuousWithinAt
    · exact fun z _ => (integratingFactor hu i _ z).differentiableAt.differentiableWithinAt
    intro z hz
    have hh := hm (interior_subset hz).1
    simp only [he,mul_zero] at hh
    have hx := nonneg_of_mul_nonneg_right hh (exp_pos _)
    rw [(integratingFactor hu i _ z).deriv,coordVel]
    apply mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
    linarith [mul_le_mul_of_nonneg_left (coordLe hw hx (footProj hw _)) (Moreau.coeff hk)]
  have hf := ha (Set.left_mem_Icc.mpr hb.2) (Set.right_mem_Icc.mpr hb.2) hb.2
  simp only [he,mul_zero,exp_zero,one_mul] at hf
  exact hp.not_ge hf

end Arc

end
end Manuscript
