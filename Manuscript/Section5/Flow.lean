-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Manuscript.Section5.DeltaPot

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma starExists {H : ℝ} (hh : 0 < H) : ∃ t, star t H := by
  let f := fun t : ℝ => exp t*t^32
  have hc : Continuous f := by unfold f;fun_prop
  have hz : f 0 = 0 := by simp [f]
  have hu : H ≤ f (H+1) := by
    have hv := one_le_pow₀ (by linarith : 1 ≤ H+1) (n:=32)
    exact (show H ≤ exp (H+1) by linarith [add_one_le_exp (H+1)]).trans
      (le_mul_of_one_le_right (exp_pos _).le hv)
  obtain ⟨t,⟨ht,_⟩,he⟩ := intermediate_value_Icc (by linarith : 0 ≤ H+1) hc.continuousOn
    (show H ∈ Set.Icc (f 0) (f (H+1)) from ⟨by linarith,hu⟩)
  exact ⟨t,ht.lt_of_ne (by intro h;subst t;linarith),he⟩

lemma starUnique {H : ℝ} (hp : 0 < H) : ∃! t, star t H := by
  obtain ⟨t,ht⟩ := starExists hp
  have h (u v : ℝ) (hu : star u H) (hv : star v H) (he : u < v) : False := by
    have hh := mul_lt_mul_of_pos_right (exp_lt_exp.mpr he) (pow_pos hu.1 32)
    exact (hh.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1.le he.le 32)
      (exp_pos v).le)).ne (hu.2.trans hv.2.symm)
  refine ⟨t,ht,fun v hv => le_antisymm (not_lt.mp (h t v ht hv)) (not_lt.mp (h v t hv ht))⟩

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

open MeasureTheory
lemma contP (hk : 0 < D.κ) (ha : 0 < a) : ContinuousAt (P D) a := by
  have hp := (minScale ha hk).1
  have hx : ∀ x, 0 < X x := fun _ => exp_pos _
  apply ContinuousAt.div (show ContinuousAt X a by unfold X;fun_prop) _ hp.ne'
  apply ContinuousAt.inf (by fun_prop)
  exact ContinuousAt.rpow_const (ContinuousAt.div continuousAt_const
    (show ContinuousAt X a by unfold X;fun_prop) (hx a).ne') (Or.inl (div_pos hk (hx a)).ne')

lemma pPos (hk : 0 < D.κ) (ha : 0 < a) : 0 < P D a :=
  div_pos (exp_pos _) (minScale ha hk).1

lemma contPart (hk : 0 < D.κ) (ha : 0 < a) (h : ∀ i ∈ S, 0 < D.b i) :
    ContinuousAt (variablePart D S) a := by
  apply ContinuousAt.mul
  · exact ContinuousAt.rpow_const (show ContinuousAt X a by unfold X;fun_prop) (Or.inr r_pos.le)
  apply tendsto_finsetSum (f:=fun j y => log ((sumPos D (prev S j) j + P D y)/D.b j)) S
  intro j hj
  have hp := add_pos_of_nonneg_of_pos (posSum D (prev S j) j) (pPos hk ha)
  exact ((continuousAt_const.add (contP hk ha)).div_const _).log (div_pos hp (h j hj)).ne'

lemma monoFactor (hk : 0 < D.κ) (ha : 8 ≤ a) (hab : a ≤ b)
    (h : ∀ i ∈ S, 0 < D.b i) : factor D S a ≤ factor D S b := by
  apply sum_le_sum
  intro i hi
  have hp := add_pos_of_nonneg_of_pos (posSum D (prev S i) i) (pPos hk (by linarith : 0 < a))
  exact log_le_log (div_pos hp (h i hi)) (div_le_div_of_nonneg_right
    (add_le_add_right (increasingP D hk ha (ha.trans hab) hab) _) (h i hi).le)

lemma scaleExp (y : ℝ) : (X y)^r = exp (y*r) := by
  rw [X,rpow_def_of_pos (exp_pos _),log_exp]

open Filter Topology
lemma pDiff {D : Data} {y : ℝ} (hk : 0 < D.κ) (hy : 0 < y)
    (hn : y^32*X y ≠ D.κ) : DifferentiableAt ℝ (P D) y := by
  have hx : 0 < X y := exp_pos _
  have hf : Continuous (fun x => x^32*X x) := by unfold X;fun_prop
  apply DifferentiableAt.div (show DifferentiableAt ℝ X y by unfold X;fun_prop) _ (minScale hy hk).1.ne'
  rcases lt_or_gt_of_ne hn with h|h
  · apply DifferentiableAt.congr_of_eventuallyEq (f:=fun x : ℝ => x^8) (by fun_prop)
    filter_upwards [hf.continuousAt.eventually (Iio_mem_nhds h),Ioi_mem_nhds hy] with x hh hp
    exact lambdaFirst hp (le_of_lt hh)
  apply DifferentiableAt.congr_of_eventuallyEq (f:=fun x : ℝ => (D.κ/X x)^((1:ℝ)/4))
    ((differentiableAt_const _ |>.div (show DifferentiableAt ℝ X y by unfold X;fun_prop) hx.ne').rpow_const
      (.inl (div_pos hk hx).ne'))
  filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds h),Ioi_mem_nhds hy] with x hh hp
  change D.κ < x^32*X x at hh
  change 0 < x at hp
  have hx' : 0 < X x := exp_pos _
  apply min_eq_right
  by_contra! ht
  have he := pow_lt_pow_left₀ ht (by positivity) (by decide : (4:ℕ) ≠ 0)
  rw [fourth (div_pos hk hx').le,← pow_mul,lt_div_iff₀ hx'] at he
  exact hh.not_ge he.le

lemma derivativePiece {D : Data} {y : ℝ} {S : Finset ℕ} (hk : 0 < D.κ)
    (hy : 8 ≤ y) (hn : y^32*X y ≠ D.κ) (hS : ∀ i ∈ S, 0 < D.b i) :
    DifferentiableAt ℝ (pot D S) y ∧ deriv (pot D S) y ≤ -r*variablePart D S y := by
  have hp : 0 < y := by linarith
  have hd : DifferentiableAt ℝ (factor D S) y := by
    apply DifferentiableAt.fun_sum
    intro j hj
    exact ((differentiableAt_const _ |>.add (pDiff hk hp hn)).div_const _).log
      (div_pos (add_pos_of_nonneg_of_pos (posSum _ _ _) (pPos hk hp)) (hS j hj)).ne'
  have he : 0 ≤ deriv (factor D S) y := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt).2
    filter_upwards [self_mem_nhdsWithin] with x hx
    change y < x at hx
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.mpr (monoFactor hk hy hx.le hS)) (sub_nonneg.mpr hx.le)
  have hg := ((((hasDerivAt_id' y).mul_const r).exp).mul hd.hasDerivAt).const_sub (base D S)
  have ht : pot D S = fun x => base D S-exp (x*r)*factor D S x := by
    ext x;rw [potEq,variablePart,scaleExp]
  simp only [Pi.mul_apply] at hg
  rw [ht,variablePart,scaleExp,hg.deriv]
  exact ⟨hg.differentiableAt,by linarith only [mul_nonneg (exp_pos (y*r)).le he]⟩

lemma smoothAfter {f : ℝ → ℝ} {g : ℝ × ℝ → ℝ} {x : ℝ}
    (hl : ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K f t)
    (hc : ContDiffAt ℝ 1 g (x,f x)) :
    ∃ K, ∃ t ∈ 𝓝 x, LipschitzOnWith K (fun z => g (z,f z)) t := by
  obtain ⟨K,t,ht,hK⟩ := hl
  obtain ⟨L,s,hs,hL⟩ := hc.exists_lipschitzOnWith
  have he := LipschitzWith.id.lipschitzOnWith.prodMk hK
  have hd := he.continuousOn.continuousAt ht
  exact ⟨_,_,inter_mem ht (hd hs),hL.comp (he.mono Set.inter_subset_left) (fun _ h => h.2)⟩

lemma localP (hk : 0 < D.κ) (ha : 0 < a) :
    ∃ K, ∃ t ∈ 𝓝 a, LipschitzOnWith K (P D) t := by
  have h₁ : ContDiffAt ℝ 1 (fun x : ℝ => x^8) a := by fun_prop
  have hx : 0 < X a := exp_pos _
  have h₂ : ContDiffAt ℝ 1 (fun x : ℝ => (D.κ/X x)^((1:ℝ)/4)) a := by
    apply ContDiffAt.rpow_const_of_ne
    · exact contDiffAt_const.div (by unfold X;fun_prop) hx.ne'
    exact (div_pos hk hx).ne'
  obtain ⟨K,t,ht,hK⟩ := h₁.exists_lipschitzOnWith
  obtain ⟨L,s,hs,hL⟩ := h₂.exists_lipschitzOnWith
  have ha₁ : LipschitzWith 1 (@Prod.fst ℝ ℝ) := by
    intro u v; simp [Prod.edist_eq]
  have ha₂ : LipschitzWith 1 (@Prod.snd ℝ ℝ) := by
    intro u v; simp [Prod.edist_eq]
  have hl : ∃ K, ∃ t ∈ 𝓝 a, LipschitzOnWith K (Λ D) t := by
    have he := (hK.mono (Set.inter_subset_left (t:=s))).prodMk (hL.mono Set.inter_subset_right)
    exact ⟨_,_,inter_mem ht hs,(ha₁.min ha₂).comp_lipschitzOnWith he⟩
  apply smoothAfter (g:=fun z => X z.1/z.2) hl
  exact ContDiffAt.div (by unfold X;fun_prop) (by fun_prop) (minScale ha hk).1.ne'

lemma potLocal (hk : 0 < D.κ) (ha : 0 < a) (h : ∀ i ∈ S, 0 < D.b i) :
    ∃ K, ∃ t ∈ 𝓝 a, LipschitzOnWith K (pot D S) t := by
  let g := fun z : ℝ × ℝ => base D S - exp (z.1*r) *
    ∑ j ∈ S, log ((sumPos D (prev S j) j+z.2)/D.b j)
  rw [show pot D S = fun x => g (x,P D x) by
    ext x; rw [potEq,variablePart,scaleExp];rfl]
  apply smoothAfter (localP hk ha)
  unfold g
  apply contDiffAt_const.sub
  apply ContDiffAt.mul (by fun_prop)
  apply ContDiffAt.sum
  intro j hj
  apply ContDiffAt.log
  · exact ContDiffAt.div (by fun_prop) contDiffAt_const (h j hj).ne'
  exact (div_pos (add_pos_of_nonneg_of_pos (posSum _ _ _) (pPos hk ha)) (h j hj)).ne'

lemma flow (hk : 0 < D.κ) (ha : 8 ≤ a) (hab : a ≤ b)
    (h : ∀ i ∈ S, 0 < D.b i) :
    IntervalIntegrable (variablePart D S) volume a b ∧
    pot D S b-pot D S a + r*(∫ y in a..b, variablePart D S y) ≤ 0 := by
  have hc : ContinuousOn (variablePart D S) (Set.Icc a b) :=
    fun y hy => (contPart hk (by linarith [hy.1]) h).continuousWithinAt
  have hv : IntervalIntegrable (variablePart D S) volume a b := hc.intervalIntegrable_of_Icc hab
  have hl : LocallyLipschitzOn (Set.uIcc a b) (pot D S) := by
    rw [Set.uIcc_of_le hab]
    intro y hy
    obtain ⟨K,t,ht,hK⟩ := potLocal hk (by linarith [hy.1] : 0 < y) h
    exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc hl
  have hac := hK.absolutelyContinuousOnInterval
  obtain ⟨z,_,hu⟩ := starUnique hk
  have hi := intervalIntegral.integral_mono_ae_restrict hab hac.intervalIntegrable_deriv
    (hv.const_mul (-r)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc,
        ae_mono Measure.restrict_le_self (volume.ae_ne z)] with y hy hn
      apply (derivativePiece hk (ha.trans hy.1) _ h).2
      intro he
      exact hn (hu y ⟨by linarith [hy.1],(mul_comm ..).trans he⟩))
  rw [hac.integral_deriv_eq_sub,intervalIntegral.integral_const_mul] at hi
  exact ⟨hv,by linarith⟩
end Upper
end
end Manuscript
