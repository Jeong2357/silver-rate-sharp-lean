-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Average

-- Adapted from SilverAudit/WorstCaseBasics.lean, v1.0.0,
-- Yechan Jeong and Youngjoon Hong.

namespace Manuscript
noncomputable section
open Filter Set Real
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
omit [CompleteSpace V] in
theorem strong_lower_at_min {μ : ℝ} {f : V → ℝ} {xstar : V}
    (hc : StrongConvexOn Set.univ μ f) (hm : ∀ x, f xstar ≤ f x) (x : V) :
    μ / 2 * ‖x - xstar‖ ^ 2 ≤ f x - f xstar := by
  let q : ℝ := μ / 2 * ‖x - xstar‖ ^ 2
  have hlim : Tendsto (fun t : ℝ => (1-t)*q) (𝓝[>] (0 : ℝ)) (𝓝 q) := by
    have hcont : Continuous (fun t : ℝ => (1-t)*q) := by fun_prop
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin,
    show Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) from
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht ht1
  have ht0 : 0 < t := ht
  have ht1' : t < 1 := ht1
  have hconv := hc.2 (mem_univ xstar) (mem_univ x)
    (show 0 ≤ 1-t by linarith) ht0.le (show (1-t)+t=1 by ring)
  have hmin := hm ((1-t) • xstar + t • x)
  rw [norm_sub_rev] at hconv
  simp only [smul_eq_mul] at hconv
  apply (mul_le_mul_iff_right₀ ht0).mp
  dsimp [q]
  nlinarith only [hconv, hmin]

theorem gradient_zero_at_min (f : V → ℝ) (g : V → V) (x : V)
    (hg : HasGradientAt f (g x) x) (hm : ∀ y, f x ≤ f y) : g x=0 := by
  have hmin : IsLocalMin f x := Filter.Eventually.of_forall hm
  have hd := hmin.hasFDerivAt_eq_zero hg.hasFDerivAt
  apply (InnerProductSpace.toDual ℝ V).injective
  simpa using hd

theorem smooth_upper_at_min (f : V → ℝ) (g : V → V) (x₀ xstar : V)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hL : ∀ x y, ‖g x-g y‖ ≤ ‖x-y‖) (hm : ∀ x, f xstar ≤ f x) :
    f x₀-f xstar ≤ ‖x₀-xstar‖^2/2 := by
  let v := x₀-xstar
  let line := fun t : ℝ => xstar+t • v
  let F := fun t : ℝ => f (line t)-(‖v‖^2/2)*t^2
  have hzero := gradient_zero_at_min f g xstar (hg xstar) hm
  have hline (t : ℝ) : HasDerivAt line v t := by
    simpa only [line,id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add xstar
  have hf (t : ℝ) : HasDerivAt F (inner ℝ (g (line t)) v-‖v‖^2*t) t := by
    have h := ((hg (line t)).hasFDerivAt.comp_hasDerivAt t (hline t)).sub
      (((hasDerivAt_id t).pow 2).const_mul (‖v‖^2/2))
    convert! h using 1
    simp only [InnerProductSpace.toDual_apply_apply,id_eq,pow_one]
    ring
  have hder (t : ℝ) (ht : t ∈ interior (Icc (0 : ℝ) 1)) : deriv F t ≤ 0 := by
    rw [(hf t).deriv]
    have ht0 : 0 ≤ t := (interior_subset ht).1
    have hl := hL (line t) xstar
    rw [hzero,sub_zero] at hl
    have he : line t-xstar=t • v := by dsimp [line]; abel
    rw [he,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht0] at hl
    have hinner := real_inner_le_norm (g (line t)) v
    have hmul := mul_le_mul_of_nonneg_right hl (norm_nonneg v)
    nlinarith
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
    (continuous_iff_continuousAt.mpr (fun t => (hf t).continuousAt)).continuousOn
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt) hder
  have h := hanti (by simp : (0 : ℝ) ∈ Icc (0 : ℝ) 1)
    (by simp : (1 : ℝ) ∈ Icc (0 : ℝ) 1) zero_le_one
  dsimp [F,line,v] at h
  simp only [one_smul,zero_smul,add_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,
    one_pow,mul_one,add_sub_cancel] at h
  linarith

theorem curvatureBounds : curvature := by
  intro κ _ u x
  have hs := strong_lower_at_min (strongConvexOn_iff_convex.mpr u.cvx) u.opt x
  have ht := smooth_upper_at_min u.f u.g x u.o u.reg.1 (by simpa using u.reg.2) u.opt
  constructor <;> linarith

lemma decreaseK {κ k ε : ℝ} {n : ℕ} {h : Fin n → ℝ} {w : Time n → ℝ}
    (hk : 0 < k) (hκ : k ≤ κ) (hr : random κ ε h w) : random k ε h w := by
  refine ⟨hr.1,?_⟩
  intro u
  have he : strong (1/κ) u.f := strongConvexOn_iff_convex.mp
    (StrongConvexOn.mono (one_div_le_one_div_of_le hk hκ) (strongConvexOn_iff_convex.mpr u.cvx))
  exact hr.2 ⟨u.d,u.f,u.g,u.o,u.x,u.reg,he,u.opt⟩
end
end Manuscript
