-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.NoCross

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

def lengthSq (W : ℝ) (x : Plane) :=
  (max (x 0-alpha W) 0)^2+(x 1+alpha W)^2
def radius (W : ℝ) (x : Plane) := sqrt ((x 0-alpha W)^2+(x 1+alpha W)^2)
def circle (W u v : ℝ) : Plane := WithLp.toLp 2 ![alpha W+u,v-alpha W]

lemma up (hw : 1 < W) (hg : g ∈ K W) : g 1 ≤ 1 := by
  nlinarith [alphaPos hw,hg.2.1,hg.2.2,sq_nonneg (max (g 0-alpha W) 0)]

lemma insideFoot (hw : 1 < W) (hx : positive x)
    (h : lengthSq W x ≤ (1+alpha W)^2) : foot W x = x := by
  apply footEq hw
  exact ⟨⟨(hx 0).le,(hx 1).le,h⟩,fun _ _ => by rw [sub_self,norm_zero];exact norm_nonneg _⟩

lemma topFoot (hw : 1 < W) (hx : positive x) (h₀ : x 0 ≤ alpha W)
    (h : (1+alpha W)^2 ≤ lengthSq W x) :
    foot W x = WithLp.toLp 2 ![x 0,1] := by
  have ha := alphaPos hw
  have he := max_eq_right (sub_nonpos.mpr h₀)
  rw [lengthSq,he] at h
  have h₁ : 1 ≤ x 1 := by nlinarith [hx 1]
  apply footEq hw
  apply (supportIff (show (WithLp.toLp 2 ![x 0,1] : Plane) ∈ K W from
    ⟨(hx 0).le,zero_le_one,by change (max (x 0-alpha W) 0)^2+(1+alpha W)^2 ≤ _;simp [he]⟩)).mpr
  intro z hz
  rw [dot]
  change (x 0-x 0)*(z 0-x 0)+(x 1-1)*(z 1-1) ≤ 0
  nlinarith [up hw hz]

lemma diskNormal (hg : g ∈ K W) (ha : 0 ≤ a)
    (h : a^2+b^2 = (1+alpha W)^2) :
    a*(g 0-(alpha W+a))+b*(g 1-(b-alpha W)) ≤ 0 := by
  let m := max (g 0-alpha W) 0
  have h₁ : m^2+(g 1+alpha W)^2 ≤ (1+alpha W)^2 := hg.2.2
  have h₂ : g 0-alpha W ≤ m := le_max_left .. 
  linarith only [h,h₁,mul_le_mul_of_nonneg_left h₂ ha,
    sq_nonneg (m-a),sq_nonneg (g 1+alpha W-b)]

lemma radialFoot (hw : 1 < W) (ha : 0 ≤ a) (hb : alpha W ≤ b)
    (h : a^2+b^2 = (1+alpha W)^2) (hc : 1 ≤ c)
    (h₀ : x 0-alpha W = c*a) (h₁ : x 1+alpha W = c*b) :
    foot W x = circle W a b := by
  have hp := alphaPos hw
  have hg : circle W a b ∈ K W := by
    change 0 ≤ alpha W+a ∧ 0 ≤ b-alpha W ∧
      max (alpha W+a-alpha W) 0 ^2+(b-alpha W+alpha W)^2 ≤ _
    rw [add_sub_cancel_left,max_eq_left ha,sub_add_cancel,h]
    exact ⟨by positivity,by linarith,le_rfl⟩
  apply footEq hw
  apply (supportIff hg).mpr
  intro z hz
  rw [dot]
  change (x 0-(alpha W+a))*(z 0-(alpha W+a))+(x 1-(b-alpha W))*(z 1-(b-alpha W)) ≤ 0
  rw [show x 0 = c*a+alpha W by linarith,show x 1 = c*b-alpha W by linarith]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc) (diskNormal hz ha h)]

lemma tipCone (hw : 1 < W) (hx : positive x)
    (h : sqrt (1+2*alpha W)*(x 1+alpha W) ≤ alpha W*(x 0-alpha W)) :
    foot W x = tip W := by
  have hp := alphaPos hw
  let w := sqrt (1+2*alpha W)
  have hw' : 0 ≤ w := sqrt_nonneg _
  have hh : w^2+(alpha W)^2 = (1+alpha W)^2 := by
    unfold w;rw [sq_sqrt (by positivity)];ring
  apply footEq hw
  apply (supportIff (tipMem hw)).mpr
  intro z hz
  rw [dot]
  change (x 0-(alpha W+w))*(z 0-(alpha W+w))+(x 1-0)*(z 1-0) ≤ 0
  apply le_of_mul_le_mul_left _ hp
  have he := mul_nonpos_of_nonneg_of_nonpos (hx 1).le (diskNormal hz hw' hh)
  have ht := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (sub_nonpos.mpr (rightmost hw hz))
  unfold w at he ⊢
  linarith only [he,ht]

end Arc

end
end Manuscript
