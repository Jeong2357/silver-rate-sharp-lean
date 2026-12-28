-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.StayTip
import Manuscript.AppendixA.TurnRate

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

lemma sqIncreasing (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0)) :
    StrictMono (fun z => lengthSq W (u z)) := by
  intro y z hy
  have h₁ := strictCoord hw hk hu h₀ 0 hy
  have h₂ := strictCoord hw hk hu h₀ 1 hy
  have hp := add_pos (staysPositive hw hk hu h₀ y 1) (alphaPos hw)
  exact add_lt_add_of_le_of_lt (pow_le_pow_left₀ (le_max_right _ _)
    (max_le_max (sub_le_sub h₁.le le_rfl) le_rfl) 2)
    (pow_lt_pow_left₀ (add_lt_add_left h₂ _) hp.le (by norm_num))

lemma arcRight (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0))
    (h : onArc W (u t)) : ∀ᶠ z in 𝓝[Set.Ici t] t, onArc W (u z) := by
  have hc : ContinuousAt (fun z => foot W (u z)) t :=
    (footLip hw).continuous.continuousAt.comp (hu t).continuousAt
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
    (hc.eventually_ne h.2.2)] with z hz hh
  exact ⟨h.1.trans ((strictCoord hw hk hu h₀ 0).monotone hz),
    h.2.1.trans ((sqIncreasing hw hk hu h₀).monotone hz),hh⟩

def motion (u : ℝ → Plane) (W t a b : ℝ) :=
  HasDerivWithinAt (fun z => foot W (u z) 0) a (Set.Ici t) t ∧
  HasDerivWithinAt (fun z => foot W (u z) 1) b (Set.Ici t) t

lemma followArc (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0))
    (h : onArc W (u t)) :
    ∃ a b, motion u W t a b ∧ 0 ≤ a ∧ b ≤ 0 := by
  have hp := staysPositive hw hk hu h₀
  have hd := (angleStep hw hu (hp t) h).1
  have he := arcRight hw hk hu h₀ h
  have ha := alphaPos hw
  obtain ⟨hs,hc,_,hr⟩ := turnBound hw (hp t) h
  refine ⟨(1+alpha W)*(cos (angle W (u t))*turnRate W (u t)),
    (1+alpha W)*(-sin (angle W (u t))*turnRate W (u t)),⟨?_,?_⟩,by positivity,
    mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hr.le)⟩
  · apply (((hd.sin.const_mul (1+alpha W)).const_add (alpha W)).hasDerivWithinAt).congr_of_eventuallyEq
    · filter_upwards [he] with z hz
      rw [ray hw (hp z) hz];rfl
    rw [ray hw (hp t) h];rfl
  apply (((hd.cos.const_mul (1+alpha W)).sub_const (alpha W)).hasDerivWithinAt).congr_of_eventuallyEq
  · filter_upwards [he] with z hz
    rw [ray hw (hp z) hz];rfl
  rw [ray hw (hp t) h];rfl

end Arc

end
end Manuscript
