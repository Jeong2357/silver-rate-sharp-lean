-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.AnySum

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open Filter Topology
def hub (x : ℝ) := if x ≤ 1 then x^2/2 else x-1/2

lemma hubRemainder (x y : ℝ) :
    0 ≤ hub y-hub x-(y-x)*min x 1 ∧ hub y-hub x-(y-x)*min x 1 ≤ (y-x)^2/2 := by
  unfold hub
  rcases le_total x 1 with hx|hx
  · rw [if_pos hx,min_eq_left hx]
    split
    · constructor <;> nlinarith [sq_nonneg (y-x)]
    rename_i hy
    constructor <;> nlinarith [sq_nonneg (y-1),sq_nonneg (x-1),mul_nonneg
      (sub_nonneg.mpr hx) (sub_nonneg.mpr (not_le.mp hy).le)]
  have he : (if x ≤ 1 then x^2/2 else x-1/2) = x-1/2 := by
    split
    · rename_i ht;rw [le_antisymm ht hx];norm_num
    rfl
  rw [he,min_eq_right hx]
  split
  · rename_i hy
    constructor <;> nlinarith [sq_nonneg (y-1),sq_nonneg (x-1),mul_nonneg
      (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  constructor <;> nlinarith [sq_nonneg (y-x)]

lemma hubDeriv (x : ℝ) : HasDerivAt hub (min x 1) x := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hc] with t ht
  have hh := hubRemainder x (x+t)
  rw [add_sub_cancel_left] at hh
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
  rw [smul_eq_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hh.1]
  nlinarith [mul_le_mul_of_nonneg_right ht.le (abs_nonneg t),sq_abs t]

def hubTrial (u : ℝ) : Trial 1 0 where
  d := 0
  f x := hub (x 0)
  g x := EuclideanSpace.single 0 (min (x 0) 1)
  x := EuclideanSpace.single 0 u
  o := 0
  reg := by
    constructor
    · intro x
      let p : Space 0 →L[ℝ] ℝ := EuclideanSpace.proj 0
      apply hasGradientAt_iff_hasFDerivAt.mpr
      convert! (hubDeriv (p x)).comp_hasFDerivAt x p.hasFDerivAt using 1
      ext y
      change ⟪EuclideanSpace.single 0 (min (x 0) 1),y⟫_ℝ = min (x 0) 1 * y 0
      simp [EuclideanSpace.inner_single_left]
    intro x y
    have he (x y : ℝ) : (EuclideanSpace.single 0 x : Space 0) - EuclideanSpace.single 0 y = EuclideanSpace.single 0 (x-y) := by ext i;fin_cases i;simp
    rw [one_mul,he,EuclideanSpace.norm_single]
    apply le_trans _ (PiLp.norm_apply_le (x-y) 0)
    change ‖min (x 0) 1-min (y 0) 1‖ ≤ ‖x 0-y 0‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    simp only [min_def]; split_ifs <;> constructor <;> linarith [le_abs_self (x 0-y 0),neg_le_abs (x 0-y 0)]
  cvx := by
    have hd : Differentiable ℝ hub := fun x => (hubDeriv x).differentiableAt
    have hc : ConvexOn ℝ Set.univ hub := by
      apply MonotoneOn.convexOn_of_deriv convex_univ hd.continuous.continuousOn hd.differentiableOn
      intro x _ y _ h
      rw [(hubDeriv _).deriv,(hubDeriv _).deriv]
      exact min_le_min_right _ h
    simp only [strong,zero_div,zero_mul,sub_zero]
    exact ⟨convex_univ,fun x _ y _ a b ha hb he =>
      hc.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) ha hb he⟩
  opt x := by
    change hub 0 ≤ hub (x 0)
    simpa using (hubRemainder 0 (x 0)).1

end
end Manuscript
