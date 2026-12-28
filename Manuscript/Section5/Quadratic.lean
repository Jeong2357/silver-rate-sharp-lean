-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.SplitFunction

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Sharp
def m := rho+1
def c := (d m-1)/2
lemma m1 : rho < m := by unfold m; linarith
lemma m2 : m < R₂ := by rw [m,R₂,rho_sq]; linarith [pos]
lemma mpos : 0 < m := pos.trans m1
lemma cp : 0 < c := by unfold c; linarith [dMid m1 m2]

lemma dLow {x : ℝ} (hx : 0 < x) (h : x ≤ rho) :
    d x-1 ≤ 2*c*(x-rho) := by
  rcases h.eq_or_lt with h|h
  · rw [h,d₁]; simp
  have ht := dChord hx h m1
  rw [d₁,show m-rho=1 by rw [m];ring,one_mul] at ht
  have hd : 0 < 1-d x := pos_of_mul_pos_right (lt_trans
    (mul_pos (mul_pos (sub_pos.mpr h) mpos) (sub_pos.mpr (dMid m1 m2))) ht) hx.le
  have ht' := ht.trans (mul_lt_mul_of_pos_right (h.trans m1) hd)
  rw [mul_right_comm (rho-x) m] at ht'
  have hh := lt_of_mul_lt_mul_right (ht'.trans_eq (mul_comm m _)) mpos.le
  unfold c
  linarith

lemma dHigh {x : ℝ} (h : rho ≤ x) (hx : x ≤ m) :
    2*c*(x-rho) ≤ d x-1 := by
  rcases h.eq_or_lt with h|h
  · rw [← h,d₁]; simp
  rcases hx.eq_or_lt with hx|hx
  · rw [hx, c,show m-rho=1 by rw [m];ring]; linarith
  have ht := dChord pos h hx
  have hd := dMid h (hx.trans m2)
  rw [d₁] at ht
  have ht' := ht.trans (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left m1 (sub_pos.mpr hx)) (sub_pos.mpr hd))
  rw [mul_right_comm (x-rho) m, mul_right_comm (m-x) m] at ht'
  have hh := lt_of_mul_lt_mul_right ht' mpos.le
  unfold c
  rw [m] at *
  linarith

def gap (x : ℝ) := g x-c*(x-rho)^2
lemma dg₁ {x : ℝ} (hx : 0 < x) (h : x ≤ R₂) :
    HasDerivAt gap (d x-1 - 2*c*(x-rho)) x := by
  have hd := (dg hx h).sub ((((hasDerivAt_id' x).sub_const rho).pow 2).const_mul c)
  rw [show d x-1 - 2*c*(x-rho) =
    d x-1-c*(↑(2:ℕ)*(x-rho)^(2-1:ℕ)*1) by norm_num;ring]
  exact hd

lemma leftGap : AntitoneOn gap (Set.Ioc 0 rho) := by
  have h : ∀ x ∈ Set.Ioc 0 rho, HasDerivAt gap (d x-1-2*c*(x-rho)) x :=
    fun _ hx => dg₁ hx.1 (hx.2.trans big.le)
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hh := interior_subset hx
  rw [(h x hh).deriv]
  exact sub_nonpos.mpr (dLow hh.1 hh.2)

lemma rightGap : MonotoneOn gap (Set.Icc rho m) := by
  have h : ∀ x ∈ Set.Icc rho m, HasDerivAt gap (d x-1-2*c*(x-rho)) x :=
    fun _ hx => dg₁ (pos.trans_le hx.1) (hx.2.trans m2.le)
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  have hh := interior_subset hx
  rw [(h x hh).deriv]
  exact sub_nonneg.mpr (dHigh hh.1 hh.2)

lemma leftMono : AntitoneOn g (Set.Ioc 0 rho) := by
  intro x hx y hy h
  have hh := leftGap hx hy h
  have hs : (y-rho)^2 ≤ (x-rho)^2 := by nlinarith [hy.2]
  unfold gap at hh
  linarith [mul_le_mul_of_nonneg_left hs cp.le]

lemma rightMono : MonotoneOn g (Set.Icc rho R₂) := by
  have h : ∀ x ∈ Set.Icc rho R₂, HasDerivAt g (d x-1) x :=
    fun _ hx => dg (pos.trans_le hx.1) hx.2
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (interior_subset hx)).differentiableAt.differentiableWithinAt)
  intro x hx
  rw [(h x (interior_subset hx)).deriv]
  rw [interior_Icc] at hx
  exact (sub_pos.mpr (dMid hx.1 hx.2)).le

lemma quadratic {x : ℝ} (hx : 0 < x) (hm : x ≤ m) :
    c*(x-rho)^2 ≤ g x-g rho := by
  have ht : gap rho ≤ gap x := by
    rcases le_total x rho with h|h
    · exact leftGap ⟨hx,h⟩ ⟨pos,le_rfl⟩ h
    exact rightGap ⟨le_rfl,m1.le⟩ ⟨h,hm⟩ h
  unfold gap at ht
  linarith

lemma lower {x : ℝ} (hx : 0 < x) : c*min 1 ((x-rho)^2) ≤ g x-g rho := by
  rcases le_total x m with h|h
  · exact le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) cp.le) (quadratic hx h)
  have he := quadratic mpos le_rfl
  rw [show m-rho=1 by rw [m];ring] at he
  have hl : g m ≤ g x := by
    rcases le_total x R₂ with ht|ht
    · exact rightMono ⟨m1.le,m2.le⟩ ⟨m1.le.trans h,ht⟩ h
    rw [gFlat ht]
    exact rightMono ⟨m1.le,m2.le⟩ ⟨big.le,le_rfl⟩ m2.le
  linarith [mul_le_of_le_one_right cp.le (min_le_left 1 ((x-rho)^2))]

lemma devSub (a b : ℝ) :
    dev a b ≤ min 1 ((a-rho)^2)+min 1 ((b-rho)^2) := by
  unfold dev
  have := sq_nonneg (a-rho)
  have := sq_nonneg (b-rho)
  grind

theorem unshifted : sharpZero := by
  refine ⟨c,cp,?_⟩
  intro a b z ha hb haz hz
  apply le_trans _ (splitLower ha hb hz)
  rcases le_total rho z with h|h
  · have hu : g z ≤ g R₂ := by
      rcases le_total z R₂ with hu|hu
      · exact rightMono ⟨h,hu⟩ ⟨big.le,le_rfl⟩ hu
      exact (gFlat hu).le
    linarith [mul_le_mul_of_nonneg_left (devSub a b) cp.le, lower ha, lower hb]
  have hu := leftMono ⟨ha,haz.trans h⟩ ⟨ha.trans_le haz,h⟩ haz
  have hm := lower pos₂
  rw [min_eq_left (by nlinarith [m2,show m=rho+1 from rfl] : 1 ≤ (R₂-rho)^2)] at hm
  have hb' := (mul_nonneg cp.le (le_min zero_le_one (sq_nonneg (b-rho)))).trans (lower hb)
  linarith [mul_le_of_le_one_right cp.le (show dev a b ≤ 1 from min_le_left _ _)]
end Sharp

end
end Manuscript
