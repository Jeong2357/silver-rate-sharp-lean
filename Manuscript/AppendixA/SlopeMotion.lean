-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.Rademacher
import Manuscript.AppendixA.ProjectionMotion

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

def inclination (W κ : ℝ) (u : ℝ → Plane) (t : ℝ) := velocity W κ (u t) 1 / velocity W κ (u t) 0

lemma smoothPath (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) :
    ContDiff ℝ 1 u := by
  have hd : Differentiable ℝ u := fun z => (hu z).differentiableAt
  rw [contDiff_one_iff_deriv,show deriv u = velocity W κ ∘ u from funext fun z => (hu z).deriv]
  exact ⟨hd,(velLip hw hk).continuous.comp hd.continuous⟩

lemma slopeLocal (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (hp : positive (u 0)) :
    LocallyLipschitz (inclination W κ u) := by
  let f := fun z : Plane => z 1/z 0
  let v := velocity W κ ∘ u
  have hl : LocallyLipschitz v :=
    (velLip hw hk).locallyLipschitz.comp (smoothPath hw hk hu).locallyLipschitz
  intro z
  have hc : ContDiffAt ℝ 1 f (v z) := by
    have he : v z 0 ≠ 0 := (velBounds hw hk (staysPositive hw hk hu hp z) 0).1.ne'
    unfold f
    fun_prop
  obtain ⟨K,S,hS,hK⟩ := hc.exists_lipschitzOnWith
  obtain ⟨L,T,hT,hL⟩ := hl z
  exact ⟨K*L,T ∩ v ⁻¹' S,inter_mem hT (hl.continuous.continuousAt hS),
    hK.comp (hL.mono Set.inter_subset_left) (fun _ h => h.2)⟩

lemma footAE (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ (foot W ∘ u) t := by
  have hl := (footLip hw).locallyLipschitz.comp (smoothPath hw hk hu).locallyLipschitz
  have he (n : ℕ) : ∀ᵐ z : ℝ, z ∈ Set.Icc (-(n:ℝ)) n →
      DifferentiableWithinAt ℝ (foot W ∘ u) (Set.Icc (-(n:ℝ)) n) z := by
    obtain ⟨_,h⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_Icc (a:=-(n:ℝ)) (b:=n)) hl.locallyLipschitzOn
    exact h.ae_differentiableWithinAt_of_mem
  filter_upwards [ae_all_iff.mpr he] with z hz
  obtain ⟨n,hn⟩ := exists_nat_gt |z|
  have hh := abs_lt.mp hn
  exact (hz n ⟨hh.1.le,hh.2.le⟩).differentiableAt (Icc_mem_nhds hh.1 hh.2)

theorem acceleration (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) :
    ∀ᵐ t : ℝ, HasDerivAt (deriv u)
      ((1/κ) • deriv u t+(1-1/κ) • deriv (foot W ∘ u) t) t := by
  filter_upwards [footAE hw hk hu] with z hz
  have hd : HasDerivAt u (deriv u z) z := (hu z).differentiableAt.hasDerivAt
  rw [show deriv u = velocity W κ ∘ u from funext fun z => (hu z).deriv]
  exact ((hu z).const_smul (1/κ)).add (hz.hasDerivAt.const_smul (1-1/κ))

lemma slopeAE (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0)) :
    ∀ᵐ t : ℝ, deriv (inclination W κ u) t ≤ 0 := by
  filter_upwards [footAE hw hk hu, acceleration hw hk hu] with t hf hd
  obtain ⟨a,b,⟨ha,hb⟩,hh⟩ := motionAt hw hk hu h₀ t
  have eq (i : Fin 2) (v : ℝ)
      (hv : HasDerivWithinAt (fun z => foot W (u z) i) v (Set.Ici t) t) :
      deriv (foot W ∘ u) t i = v := by
    have he : HasDerivAt (fun z => foot W (u z) i) (deriv (foot W ∘ u) t i) t :=
      (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hf.hasDerivAt
    exact (he.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (hv.derivWithin (uniqueDiffWithinAt_Ici _))
  rw [show deriv u = velocity W κ ∘ u from funext fun z => (hu z).deriv] at hd
  have h (i : Fin 2) : HasDerivAt (fun z => velocity W κ (u z) i)
      ((1/κ)*velocity W κ (u t) i + (1-1/κ)*deriv (foot W ∘ u) t i) t :=
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hd
  have hp := staysPositive hw hk hu h₀ t
  have hx := (velBounds hw hk hp 0).1
  have hy := (velBounds hw hk hp 1).1
  change deriv ((fun z => velocity W κ (u z) 1) / fun z => velocity W κ (u z) 0) t ≤ 0
  rw [((h 1).div (h 0) hx.ne').deriv,eq 0 a ha,eq 1 b hb]
  apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  rcases hh with ⟨hh,hg⟩|⟨rfl,rfl⟩
  · linarith only [mul_nonneg (mul_nonneg (Moreau.coeff hk) hh) hy.le,
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Moreau.coeff hk) hg) hx.le]
  exact le_of_eq (by ring)

lemma slopeAnti (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0)) :
    Antitone (inclination W κ u) := by
  intro a b hab
  obtain ⟨_,hl⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc (a:=a) (b:=b)) (slopeLocal hw hk hu h₀).locallyLipschitzOn
  have hac := hl.absolutelyContinuousOnInterval
  have hc := intervalIntegral.integral_mono_ae_restrict hab hac.intervalIntegrable_deriv
    (intervalIntegrable_const (c:=(0:ℝ)))
    (ae_mono Measure.restrict_le_self (slopeAE hw hk hu h₀))
  rw [hac.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_zero] at hc
  exact sub_nonpos.mp hc
end Arc
end
end Manuscript
