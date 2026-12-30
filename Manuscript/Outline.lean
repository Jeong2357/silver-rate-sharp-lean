-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Consequences
import Manuscript.Section3.Curvature
import Manuscript.Section4.Large
import Manuscript.Section7.ScalarProofs
import Manuscript.Definitions
import Manuscript.Section3.Quadratics
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Manuscript.Section7.CentralScale
import Manuscript.Section5.SharpProof
import Manuscript.Section4.Layer
import Manuscript.Section5.UpperBase
import Manuscript.Section5.UpperLimit
import Manuscript.Section4.Maximum

namespace Manuscript.Outline
noncomputable section
open Real Filter Topology
open scoped InnerProductSpace
variable {L m : ℝ}

lemma tangentLower (u : Trial L m) (x z : Space u.d) :
    u.f x + ⟪u.g x,z-x⟫_ℝ + m/2*‖z-x‖^2 ≤ u.f z := by
  let v := z-x
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hf := ((u.reg.1 x).hasFDerivAt)
  have hf' : HasDerivAt (fun t : ℝ => u.f (x+t • v)) ⟪u.g x,v⟫_ℝ 0 :=
    by
      have hd := (show HasFDerivAt u.f (InnerProductSpace.toDual ℝ _ (u.g x)) (x+(0:ℝ) • v) by simpa using hf).comp_hasDerivAt 0 hline
      exact hd
  have hc := strongConvexOn_iff_convex.mpr u.cvx
  have ht := hf'.tendsto_slope.mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  have he : Tendsto (fun t : ℝ => u.f z-u.f x - (1-t)*m/2*‖z-x‖^2) (𝓝[>] 0)
      (𝓝 (u.f z-u.f x - (1-0)*m/2*‖z-x‖^2)) :=
    (show Continuous (fun t : ℝ => u.f z-u.f x - (1-t)*m/2*‖z-x‖^2) by fun_prop).continuousWithinAt
  suffices ⟪u.g x,v⟫_ℝ ≤ u.f z-u.f x - (1-0)*m/2*‖z-x‖^2 by dsimp [v] at this;linarith
  apply le_of_tendsto_of_tendsto ht he
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with t ht ht'
  have hp : 0 < t := ht
  have h := hc.2 (Set.mem_univ x) (Set.mem_univ z) (show 0 ≤ 1-t by exact sub_nonneg.mpr (le_of_lt ht')) hp.le (by ring)
  rw [show (1-t) • x + t • z = x+t • v by dsimp [v]; module, norm_sub_rev] at h
  simp only [smul_eq_mul] at h
  rw [slope_def_field]
  simp only [zero_smul,add_zero,sub_zero]
  rw [div_le_iff₀ hp]
  linarith

lemma descent (u : Trial L m) (hL : 0 < L) (hm : 0 ≤ m) (x : Space u.d) :
    let z := x-(1/L) • u.g x
    u.f z ≤ u.f x ∧ 2*(u.f z-u.f u.o)+L*‖z-u.o‖^2 ≤ (L-m)*‖x-u.o‖^2 := by
  let f (y : Space u.d) := (1/L)*(u.f y-⟪u.g x,y⟫_ℝ)
  let g (y : Space u.d) := (1/L) • (u.g y-u.g x)
  have hd (y) : HasGradientAt f (g y) y := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    convert! ((u.reg.1 y).hasFDerivAt.sub (InnerProductSpace.toDual ℝ _ (u.g x)).hasFDerivAt).const_mul (1/L) using 1
    ext v
    simp [g]
  have hl (y z) : ‖g y-g z‖ ≤ ‖y-z‖ := by
    unfold g
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),one_div,inv_mul_le_iff₀ hL]
    exact u.reg.2 y z
  have hmin (y) : f x ≤ f y := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h := tangentLower u x y
    rw [inner_sub_right] at h
    linarith [show 0 ≤ m/2*‖y-x‖^2 by positivity]
  let z := x-(1/L) • u.g x
  have h := smooth_upper_at_min f g z x hd hl hmin
  dsimp [f,z] at h
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,sub_right_comm,sub_self,zero_sub,
    norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at h
  have hz : 2*L*(u.f z-u.f x) ≤ -‖u.g x‖^2 := by
    dsimp [z]
    field_simp at h
    linarith
  have hu := tangentLower u x u.o
  rw [← neg_sub x,inner_neg_right,norm_neg] at hu
  constructor
  · apply le_of_sub_nonpos
    apply nonpos_of_mul_nonpos_right _ (by positivity : 0 < 2*L)
    linarith [sq_nonneg ‖u.g x‖]
  rw [sub_right_comm, norm_sub_sq_real, norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    real_inner_smul_right,real_inner_comm]
  apply le_of_mul_le_mul_left _ hL
  field_simp
  nlinarith only [hz,mul_le_mul_of_nonneg_left hu hL.le]

/-- The convex fixed-step estimate from the first paragraph. -/
theorem constantConvex (u : Trial L 0) (hL : 0 < L) (n : ℕ) :
    2*n*(u.f (iterate (fun _ : Fin n => 1/L) u.g u.x n)-u.f u.o) ≤ L*‖u.x-u.o‖^2 := by
  let x := iterate (fun _ : Fin n => 1/L) u.g u.x
  have h (i : ℕ) (hi : i ≤ n) :
      2*i*(u.f (x i)-u.f u.o) + L*‖x i-u.o‖^2 ≤ L*‖u.x-u.o‖^2 := by
    induction i with
    | zero => simp [x,iterate]
    | succ i ih =>
      have e : x (i+1) = x i-(1/L) • u.g (x i) := updateEq _ _ _ _ _ ⟨i,hi⟩
      obtain ⟨ha,hb⟩ := descent u hL le_rfl (x i)
      rw [e,Nat.cast_succ]
      nlinarith only [hb,ih (by omega), mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) i)]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (h n le_rfl)

/-- Upper complexity at constant step 1/L. -/
theorem constantUpper {κ ε : ℝ} (hk : 1 ≤ κ) (hL : 0 < L) (he : 0 < ε)
    (n : ℕ) (hn : κ*log (1/ε) ≤ n) :
    guarantee κ L ε (fun _ : Fin n => 1/L) false := by
  intro u
  refine ⟨Fin.last n,fun _ => rfl,?_⟩
  let x := iterate (fun _ : Fin n => 1/L) u.g u.x
  have hk' := zero_lt_one.trans_le hk
  have h (i : ℕ) (hi : i ≤ n) :
      ‖x i-u.o‖^2 ≤ exp (-(i:ℝ)/κ)*‖u.x-u.o‖^2 := by
    induction i with
    | zero => simp [x,iterate]
    | succ i ih =>
      have e : x (i+1) = x i-(1/L) • u.g (x i) := updateEq _ _ _ _ _ ⟨i,hi⟩
      have hb := (descent u hL (by positivity) (x i)).2
      have hs : ‖x (i+1)-u.o‖^2 ≤ (1-1/κ)*‖x i-u.o‖^2 := by
        apply le_of_mul_le_mul_left _ hL
        rw [e,← mul_assoc L (1-1/κ),show L*(1-1/κ) = L-L/κ by ring]
        linarith [u.opt (x i - (1/L) • u.g (x i))]
      rw [Nat.cast_succ,show -((i:ℝ)+1)/κ = -1/κ + -i/κ by ring,exp_add,mul_assoc]
      exact hs.trans ((mul_le_mul_of_nonneg_right (show 1-1/κ ≤ exp (-1/κ) by
        simpa only [neg_div, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-1/κ)) (sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le))
  apply (h n le_rfl).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← Real.log_le_log_iff (Real.exp_pos _) he,Real.log_exp,div_le_iff₀ hk']
  rw [one_div,log_inv] at hn
  linarith

/-- Constant-step lower complexity, even with a best-iterate guarantee. -/
theorem constantLower {κ ε b : ℝ} (hk : 2 ≤ κ) (hL : 0 < L) (he : 0 < ε)
    (n : ℕ) (hg : guarantee κ L ε (fun _ : Fin n => b) true) :
    κ*log (1/ε) ≤ 8*n := by
  let d := b*L
  have hp : 0 < κ := by linarith
  have h₁ : 1/κ ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  -- One of the endpoint curvatures gives a multiplier of magnitude at least a.
  let a := (κ-1)/(κ+1)
  have ha : 0 < a := div_pos (by linarith) (by linarith)
  have ha' : a ≤ 1 := (div_le_one (by linarith : 0 < κ+1)).mpr (by linarith)
  have heq : a*(κ+1) = κ-1 := div_mul_cancel₀ _ (by linarith)
  obtain ⟨t,ht,hd⟩ : ∃ t ∈ Set.Icc (1/κ) 1, a ≤ |1-t*d| := by
    rcases le_total d (1+a) with h|h
    · refine ⟨1/κ,⟨le_rfl,h₁⟩,le_trans ?_ (le_abs_self _)⟩
      rw [one_div,inv_mul_eq_div,le_sub_comm,div_le_iff₀ hp]
      nlinarith
    exact ⟨1,⟨h₁,le_rfl⟩,by linarith [neg_le_abs (1-1*d)]⟩
  obtain ⟨w,hw⟩ := Reduction.randomIndex κ (by linarith) ε he n _ (guaranteeScale hL _ hg)
  have hz : a^(2*n) ≤ ε := by
    apply le_trans _ (Reduction.quadratic_random (by linarith) hw ht)
    rw [expectation,← one_mul (a^(2*n)),← hw.1.2,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw.1.1 i)
    have hh : scaled (fun _ : Fin n => b) L = fun _ => d := rfl
    rw [hh, Reduction.quadraticMultiplier,List.ofFn_const,List.take_replicate,
      min_eq_left (Nat.le_of_lt_succ i.isLt),List.map_replicate,List.prod_replicate]
    rw [mul_comm 2,pow_mul]
    rw [← sq_abs ((1-t*d)^i.val),abs_pow]
    apply pow_le_pow_left₀ (by positivity)
    exact (pow_le_pow_of_le_one ha.le ha' (Nat.le_of_lt_succ i.isLt)).trans (pow_le_pow_left₀ ha.le hd _)
  have hlog := log_le_log (pow_pos ha (2*n)) hz
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat] at hlog
  have hl := log_le_sub_one_of_pos (inv_pos.mpr ha)
  rw [log_inv] at hl
  have hu : a⁻¹ ≤ 1+4/κ := by
    rw [inv_le_iff_one_le_mul₀ ha]
    unfold a
    have hpos : 0 < κ+1 := by linarith
    field_simp
    nlinarith
  rw [one_div,log_inv]
  have hq : -log a*κ ≤ 4 := (le_div_iff₀ hp).mp (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_right hlog hp.le,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) n)]
end
end Manuscript.Outline

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

/-- The class in §1.1 has a unique minimizer without assuming one is supplied. -/
lemma uniqueMinimum {d : ℕ} {m L : ℝ} {f : Space d → ℝ} {g : Space d → Space d}
    (hm : 0 < m) (hf : smooth L f g) (hc : strong m f) :
    ∃! o, minimizer f o := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (hf.1 x).hasFDerivAt.continuousAt
  have hsc : StrongConvexOn Set.univ m f := strongConvexOn_iff_convex.mpr hc
  have h0 : (0 : Space d) ∈ Metric.closedBall 0 1 := Metric.mem_closedBall_self zero_le_one
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (0 : Space d) 1).exists_isMinOn
    ⟨_,h0⟩ hcont.continuousOn
  have hmin : f z ≤ f 0 := hz h0
  let R := 1+2*(f 0-f z)/m
  have hr : 1 ≤ R := le_add_of_nonneg_right (div_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hmin)) hm.le)
  obtain ⟨o,_,ho⟩ := (isCompact_closedBall (0 : Space d) R).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self (zero_le_one.trans hr)⟩ hcont.continuousOn
  have hopt : minimizer f o := by
    intro x
    by_cases hx : ‖x‖ ≤ R
    · exact ho (by simpa [Metric.mem_closedBall])
    apply le_trans (show f o ≤ f 0 from ho (Metric.mem_closedBall_self (zero_le_one.trans hr)))
    by_contra! hx'
    have hn := lt_of_not_ge hx
    have hp := zero_lt_one.trans (hr.trans_lt hn)
    let t := 1/‖x‖
    have ht : 0 < t := by unfold t; positivity
    have ht' : t ≤ 1 := (div_le_one hp).mpr (hr.trans hn.le)
    have htt : t*‖x‖ = 1 := one_div_mul_cancel hp.ne'
    have hs := hsc.2 (Set.mem_univ (0 : Space d)) (Set.mem_univ x)
      (sub_nonneg.mpr ht') ht.le (by ring)
    rw [smul_zero,zero_add,zero_sub,norm_neg,smul_eq_mul,smul_eq_mul] at hs
    have hu : f z ≤ f (t • x) := hz (by
      rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht,htt])
    have he : (1-t)*t*‖x‖^2 = ‖x‖-1 := by
      calc
        _ = (‖x‖-t*‖x‖)*(t*‖x‖) := by ring
        _ = _ := by rw [htt,mul_one]
    have hR : 2*(f 0-f z) < (‖x‖-1)*m :=
      (div_lt_iff₀ hm).mp (by unfold R at hn;linarith)
    linarith only [hs,hu,hR,mul_lt_mul_of_pos_left hx' ht,congrArg (fun a : ℝ => m*a) he]
  refine ⟨o,hopt,?_⟩
  intro u hu
  by_contra hne
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (lt_of_lt_of_le (by positivity) (strong_lower_at_min hsc hopt u)).not_ge
    (sub_nonpos.mpr (hu o))

lemma classMinimum {d : ℕ} {κ L : ℝ} {f : Space d → ℝ} {g : Space d → Space d}
    (hk : 1 ≤ κ) (hl : 0 < L) (hf : smooth L f g) (hc : strong (L/κ) f) :
    ∃! o, minimizer f o :=
  uniqueMinimum (div_pos hl (zero_lt_one.trans_le hk)) hf hc

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open Filter Topology

lemma countStep {n : ℕ} (h : Fin n → ℝ) (w : Time n → ℝ) (A B : ℝ)
    (he : ∀ i, A ≤ h i ↔ B ≤ h i) : N h w A = N h w B := by
  unfold N expectation
  apply sum_congr rfl
  intro i _
  have hu : ((List.ofFn h).take i.val).filter (fun b => decide (A ≤ b)) =
      ((List.ofFn h).take i.val).filter (fun b => decide (B ≤ b)) := by
    apply List.filter_congr
    intro b hb
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hb)
    simp [he j]
  unfold count
  simp only [hu]

lemma countLeft {n : ℕ} (h : Fin n → ℝ) (w : Time n → ℝ) (A : ℝ) :
    ContinuousWithinAt (N h w) (Set.Iic A) A := by
  have he : ∀ᶠ B in 𝓝[≤] A, ∀ i, A ≤ h i ↔ B ≤ h i := by
    rw [eventually_all]
    intro i
    rcases le_or_gt A (h i) with hs|hs
    · filter_upwards [self_mem_nhdsWithin] with B hB
      exact iff_of_true hs ((Set.mem_Iic.mp hB).trans hs)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hs)] with B hB
    exact iff_of_false hs.not_ge (Set.mem_Ioi.mp hB).not_ge
  exact tendsto_const_nhds.congr' (he.mono fun B hB => countStep h w A B hB)

lemma positiveG4 {D : Data} {k j : ℕ} {y : ℝ} (hy : 0 < y)
    (hp : ∀ i ∈ Ioo k j, 0 ≤ D.b i) : G4 D y k j := by
  intro w hw _
  have he : sumNeg D k w = 0 := by
    apply sum_eq_zero
    intro i hi
    exact max_eq_right (neg_nonpos.mpr (hp i (mem_Ioo.mpr
      ⟨(mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2.trans (mem_Ioo.mp hw).2⟩)))
  rw [he,X,margin]
  positivity

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open Filter Topology

lemma arbitrarilyLargeScale (A : ℝ) : uniform fun D y => A ≤ Λ D y := by
  intro B _
  let a := max 1 A
  have ha : 1 ≤ a := le_max_left _ _
  have hp : 0 < a := zero_lt_one.trans_le ha
  refine ⟨a,ha,a^4,one_le_pow₀ ha,?_⟩
  intro D hd y hy hh
  have hk := (zero_lt_one.trans hd.1)
  have hx : 0 < X y := exp_pos _
  have hu := hd.2.2.2.2.1.2.1.trans (div_le_div_of_nonneg_left hk.le hx
    ((lt_log_iff_exp_lt hd.2.1).mp hh).le)
  apply (le_max_right 1 A).trans
  apply le_min
  · exact hy.trans (by simpa using pow_le_pow_right₀ (ha.trans hy) (by decide : 1 ≤ (8:ℕ)))
  by_contra! hn
  have he := pow_lt_pow_left₀ hn (rpow_pos_of_pos (div_pos hk hx) _).le (by decide : (4:ℕ) ≠ 0)
  rw [fourth (div_pos hk hx).le] at he
  exact he.not_ge hu

lemma scalePower (a : ℝ) : uniform fun D y => (Λ D y)^a ≤ (X y)^((1:ℝ)/100) := by
  intro B hB
  obtain ⟨s,hs,M,hm,h⟩ := arbitrarilyLargeScale 1 B hB
  refine ⟨max s ((1600*|a|)^2),hs.trans (le_max_left _ _),M,hm,?_⟩
  intro D hd y hy hh
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hy
  have h₃ := hs.trans h₁
  have hp := zero_lt_one.trans_le h₃
  have hl := h D hd y h₁ hh
  have hq := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/2)
  rw [← sqrt_eq_rpow] at hq
  have ht := mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le h₂) (sqrt_nonneg y)
  rw [mul_self_sqrt hp.le] at ht
  apply (rpow_le_rpow_of_exponent_le hl (le_abs_self a)).trans
  apply (rpow_le_rpow (zero_le_one.trans hl) (show Λ D y ≤ y^8 from min_le_left _ _) (abs_nonneg a)).trans
  rw [rpow_def_of_pos (by positivity),X,rpow_def_of_pos (exp_pos _),log_exp,log_pow,exp_le_exp]
  push_cast
  linarith only [ht,mul_le_mul_of_nonneg_right hq (abs_nonneg a)]

end
end Manuscript

namespace Manuscript.Outline
noncomputable section
open Real Filter Topology Finset
open scoped Classical

def quadraticMean {n : ℕ} (h : Fin n → ℝ) (w : Time n → ℝ) (κ : ℝ) :=
  κ * ∫ t in 1/κ..2/κ, expectation w (fun i =>
    log |Reduction.quadraticMultiplier t ((List.ofFn h).take i.val)|)

def averageClaim : Prop := ∃ C > 0, ∀ κ ≥ (2:ℝ), ∀ ε > (0:ℝ), ε ≤ 1 →
  ∀ n : ℕ, κ^r ≤ n → ∀ h : Fin n → ℝ, ∀ w, random κ ε h w →
  -C*n*κ^(-r) ≤ quadraticMean h w κ ∧ quadraticMean h w κ ≤ -log (1/ε)/2

def clipped (x : ℝ) := min 1 (max (-1) x)
def exampleClaim : Prop := ∀ (h x : ℕ → ℝ) (k j : ℕ), k < j →
  (∀ i ∈ Ioo k j, 0 < h i) → x k = 1 + ∑ i ∈ Ioo k j, h i →
  (∀ i ∈ Ico k j, x (i+1) = x i - h (i+1)*clipped (x i)) →
  x (j-1) = 1 ∧ x j = 1-h j
def exampleLimit : Prop := Tendsto (fun z : ℝ × ℝ => (|1-z.2|/|1+z.1|)/(z.2/z.1))
  (atTop ×ˢ atTop) (𝓝 1)
def splitClaim : Prop := ∀ a b h j : ℝ, 0 < a → 0 < b → 0 < h →
  h/(a*h)*(j/(b*h)) = (a+b+1)/(a*b)*(j/(a*h+h+b*h))
def slack (a b : ℝ) := log ((a+b+1)/(a*b))-gamma*((a+b+1)^r-a^r-b^r)
def changeClaim : Prop := (∀ a b : ℝ, 0 < a → 0 < b → 0 ≤ slack a b) ∧ slack rho rho = 0
def excessClaim : Prop := ∃ c > 0, ∀ y ≥ (1:ℝ), ∀ a b : ℝ, 0 < a → 0 < b →
  y^((-4:ℝ)/5) < (a-rho)^2+(b-rho)^2 → c*y^((-4:ℝ)/5) ≤ slack a b

def height (m : ℕ) := 1+rho^m/rho
def silver (i : ℕ) := height (padicValNat 2 i)
def schedule (k : ℕ) : Fin (2^k-1) → ℝ := fun i => silver (i.val+1)
def sideClaim : Prop := ∀ v : ℕ, 0 < v → ∀ m : ℕ, padicValNat 2 v = m →
  (∑ i ∈ Ioo (v-2^m) v, silver i) = rho^m-1 ∧
  (∑ i ∈ Ioo v (v+2^m), silver i) = rho^m-1
def sideLimit : Prop := Tendsto (fun m : ℕ => (rho^m-1)/height m) atTop (𝓝 rho)
def countClaim : Prop := ∃ c > 0, ∀ k : ℕ, ∀ A ≥ (1:ℝ), (∃ i, A ≤ schedule k i) →
  c*((2^k-1:ℕ):ℝ)*A^(-r) ≤ N (schedule k) (fun i => if i.val = 2^k-1 then 1 else 0) A

def above (D : Data) (i : ℕ) (y : ℝ) := (Icc 1 i).filter fun j => X y < D.b j
/-- S_I > 0 for each interval ending at a cut in T. -/
def valid (D : Data) (T : Finset ℕ) := ∀ j ∈ T, 0 < sumPos D (prev T j) j
def logSum (D : Data) (T : Finset ℕ) := ∑ j ∈ T, log (sumPos D (prev T j) j / D.b j)
def powerSum (D : Data) (T : Finset ℕ) := ∑ j ∈ T, (sumPos D (prev T j) j)^r
/-- F(y) with P = 0 in the paragraph of Section 2 explaining the upper bound of Section 5. -/
def F0 (D : Data) (y : ℝ) := (X y)^r * D.avg (fun i => logSum D (above D i y))
/-- U(y) in the same upper bound, using the positive sums S_I. -/
def U0 (D : Data) (y : ℝ) := gamma * D.avg (fun i => powerSum D (above D i y))
def outlineBound : Prop := ∀ D : Data, law D.w → 1 < D.H → D.H ≤ D.κ →
  (∀ y ∈ Set.Ico 0 (log D.H), 0 ≤ F0 D y) →
  (∀ y ∈ Set.Ico 0 (log D.H), ∀ i : Time D.n, 0 < D.w i → valid D (above D i.val y)) →
  AntitoneOn (fun y => U0 D y - F0 D y) (Set.Ico 0 (log D.H)) ∧
    p*D.H^r*N D.h D.w D.H ≤ U0 D 0 ∧ U0 D 0 ≤ gamma*D.n

def figureClaim : Prop := ∀ D : Data, ∀ k a b c j : ℕ, k < a → a < b → b < c → c < j →
  0 < D.b a → 0 < D.b b → 0 < D.b c →
  sumPos D k a = rho*D.b a → sumPos D a b = rho*D.b a →
  sumPos D k b = rho*D.b b → sumPos D b j = rho*D.b b →
  sumPos D b c = rho*D.b c → sumPos D c j = rho*D.b c →
  D.b a = D.b b/rho ∧ D.b c = D.b b/rho ∧ sumPos D k a = D.b b ∧ sumPos D a b = D.b b ∧
  sumPos D b c = D.b b ∧ sumPos D c j = D.b b ∧ sumPos D k j = rho^2*D.b b
def signClaim : Prop := ∀ u : Split, u.a < u.b → u.b < u.c →
  (∑ i : Fin 5, (-1:ℝ)^(subsets u i).card * beta i) = 0
end
end Manuscript.Outline

namespace Manuscript.Outline
noncomputable section
open Real Filter Topology Finset
open scoped Classical

theorem exampleRun : exampleClaim := by
  intro h x k j hkj hp hx hr
  have step (i : ℕ) (hi : k ≤ i) (hj : i < j) :
      x i = 1 + ∑ t ∈ Ioo i j, h t := by
    induction i, hi using Nat.le_induction with
    | base => exact hx
    | succ i hi ih =>
      have he : Ioo i j = insert (i+1) (Ioo (i+1) j) := by
        ext t; simp only [mem_Ioo,mem_insert]; omega
      have hg := ih (by omega)
      have hl : 1 ≤ x i := hg.symm ▸ le_add_of_nonneg_right
        (sum_nonneg fun t ht => (hp _ (mem_Ioo.mpr ⟨hi.trans_lt (mem_Ioo.mp ht).1,(mem_Ioo.mp ht).2⟩)).le)
      rw [hr i (mem_Ico.mpr ⟨hi,by omega⟩),clipped,max_eq_right (by linarith),min_eq_left hl,hg,
        he,sum_insert (by simp)]
      ring
  have h₁ := step (j-1) (by omega) (by omega)
  rw [show Ioo (j-1) j = ∅ by ext t; simp; omega,sum_empty,add_zero] at h₁
  have h₂ := hr (j-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j),h₁] at h₂
  exact ⟨h₁,by simpa [clipped] using h₂⟩

theorem exampleAsymptotic : exampleLimit := by
  have h₁ : Tendsto (fun z : ℝ × ℝ => z.1) (atTop ×ˢ atTop) atTop := tendsto_fst
  have h₂ : Tendsto (fun z : ℝ × ℝ => z.2) (atTop ×ˢ atTop) atTop := tendsto_snd
  have ht := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (tendsto_inv_atTop_zero.comp h₂)).div
    (tendsto_const_nhds (x:=(1:ℝ)) |>.add (tendsto_inv_atTop_zero.comp h₁)) (by norm_num)
  rw [sub_zero,add_zero,div_one] at ht
  apply ht.congr'
  filter_upwards [h₁.eventually (eventually_gt_atTop 1),h₂.eventually (eventually_gt_atTop 1)]
    with z hz hz'
  dsimp at *
  rw [abs_of_neg (by linarith : 1-z.2 < 0),abs_of_pos (by linarith : 0 < 1+z.1)]
  have : 0 < z.1 := by linarith
  have : 0 < z.2 := by linarith
  field_simp
  ring

theorem division : splitClaim := by
  intro a b h j ha hb hh
  field_simp
  ring

/-- A positive-step case of the split before (2.4). The indices k+1 and v+1 give positive summands on the two sides. -/
theorem divisionAt (D : Data) {k v j : ℕ} (hl : k+1 < v) (hr : v < j-1)
    (h : ∀ i ∈ Ioo k j, 0 < D.b i) :
    let a := sumPos D k v / D.b v
    let b := sumPos D v j / D.b v
    0 < a ∧ 0 < b ∧
      D.b v / (a*D.b v) * (D.b j / (b*D.b v)) =
        (a+b+1)/(a*b) * (D.b j / sumPos D k j) := by
  have hv := h v (mem_Ioo.mpr (by omega))
  have side (u w : ℕ) (hu : k ≤ u) (hw : w ≤ j) (he : u+1 < w) : 0 < sumPos D u w := by
    unfold sumPos
    apply sum_pos' (fun _ _ => le_max_right _ _)
    exact ⟨u+1, mem_Ioo.mpr (by omega),
      (h (u+1) (mem_Ioo.mpr (by omega))).trans_le (le_max_left _ _)⟩
  intro a b
  have ha : 0 < a := div_pos (side k v le_rfl (by omega) hl) hv
  have hb : 0 < b := div_pos (side v j (by omega) le_rfl (by omega)) hv
  refine ⟨ha,hb,?_⟩
  rw [division a b (D.b v) (D.b j) ha hb hv,
    show a*D.b v = sumPos D k v from div_mul_cancel₀ _ hv.ne',
    show b*D.b v = sumPos D v j from div_mul_cancel₀ _ hv.ne',
    Back.splitMass D (mem_Ioo.mpr (show k < v ∧ v < j by omega)) hv]

lemma deviationBound : ∃ c > 0, ∀ a b : ℝ, 0 < a → 0 < b → c*dev a b ≤ slack a b := by
  obtain ⟨c,hc,C,_,hs⟩ := sharp
  refine ⟨c,hc,?_⟩
  intro a b ha hb
  have ht := hs a b 0 ha.le hb.le le_rfl zero_le_one (by simpa) (by simpa)
  rw [zero_rpow r_pos.ne',mul_zero,sub_zero,add_zero,add_zero,add_zero] at ht
  unfold slack
  linarith

theorem changeAtSilver : changeClaim := by
  obtain ⟨c,hc,hs⟩ := deviationBound
  constructor
  · intro a b ha hb
    exact (mul_nonneg hc.le (le_min zero_le_one (by positivity))).trans (hs a b ha hb)
  have hr : 0 < rho := by linarith [rho_gt_two]
  rw [slack,show rho+rho+1=rho^2 by linarith [rho_sq],← sq,div_self (by positivity),log_one,
    ← rpow_natCast_mul hr.le, mul_comm ((2:ℕ):ℝ) r, rpow_mul_natCast hr.le,rho_r]
  ring

theorem outsideSilver : excessClaim := by
  obtain ⟨c,hc,hs⟩ := deviationBound
  refine ⟨c,hc,?_⟩
  intro y hy a b ha hb he
  apply le_trans _ (hs a b ha hb)
  exact mul_le_mul_of_nonneg_left
    (le_min (rpow_le_one_of_one_le_of_nonpos hy (by norm_num)) he.le) hc.le

theorem skyline : figureClaim := by
  intro D k a b c j hka hab hbc hcj ha hb hc h₁ h₂ h₃ h₄ h₅ h₆
  have hr : 0 < rho := by linarith [rho_gt_two]
  have left := Back.splitMass D (mem_Ioo.mpr ⟨hka,hab⟩) ha
  have right := Back.splitMass D (mem_Ioo.mpr ⟨hbc,hcj⟩) hc
  have mid := Back.splitMass D (mem_Ioo.mpr ⟨hka.trans hab,hbc.trans hcj⟩) hb
  have he : rho * D.b a = D.b b := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination -left + h₃ - h₁ - h₂ + D.b a * rho_sq
  have hf : rho * D.b c = D.b b := by
    apply mul_left_cancel₀ hr.ne'
    linear_combination -right + h₄ - h₅ - h₆ + D.b c * rho_sq
  refine ⟨(eq_div_iff hr.ne').mpr ((mul_comm ..).trans he),
    (eq_div_iff hr.ne').mpr ((mul_comm ..).trans hf),h₁.trans he,h₂.trans he,h₅.trans hf,h₆.trans hf,?_⟩
  rw [mid,h₃,h₄,rho_sq];ring

theorem skylineSigns : signClaim := by
  intro u hab hbc
  simp [subsets,beta,Fin.sum_univ_succ,hab.ne,hbc.ne,(hab.trans hbc).ne]
  <;> norm_num

end
end Manuscript.Outline

namespace Manuscript.Outline
noncomputable section
open Real Filter Topology Finset
open scoped Classical

lemma hr : 1 < rho := by linarith [rho_gt_two]

theorem silverFormula (i : ℕ) (hi : 0 < i) :
    let m := padicValNat 2 i
    2^m ∣ i ∧ ¬2^(m+1) ∣ i ∧ silver i = 1+rho^((m:ℤ)-1) := by
  dsimp
  refine ⟨(padicValNat_dvd_iff_le hi.ne').mpr le_rfl,pow_succ_padicValNat_not_dvd hi.ne',?_⟩
  rw [zpow_sub₀ (zero_lt_one.trans hr).ne',zpow_one,zpow_natCast]
  rfl

lemma alignedSum (m v : ℕ) (hv : 2^m ∣ v) :
    ∑ i ∈ Ioo v (v+2^m), silver i = rho^m-1 := by
  induction m generalizing v with
  | zero =>
    rw [pow_zero,pow_zero,sub_self,show Ioo v (v+1) = ∅ by ext i;simp,sum_empty]
  | succ m ih =>
    obtain ⟨u,hu⟩ := hv
    have he : v+2^m = 2^m*(2*u+1) := by rw [hu,pow_succ];ring
    have hm : padicValNat 2 (v+2^m) = m := by
      rw [he,padicValNat.mul (by positivity) (by positivity),padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (by omega),add_zero]
    have hp : 0 < 2^m := by positivity
    have h₁ : 2^m ∣ v := ⟨2*u,by rw [hu,pow_succ];ring⟩
    have h₂ : 2^m ∣ v+2^m := ⟨_,he⟩
    have h₃ : Ioo v (v+2^(m+1)) = insert (v+2^m) (Ioo v (v+2^m) ∪ Ioo (v+2^m) (v+2^m+2^m)) := by
      ext i;simp only [mem_Ioo,mem_insert,mem_union,pow_succ];omega
    have hd : Disjoint (Ioo v (v+2^m)) (Ioo (v+2^m) (v+2^m+2^m)) := by
      simp only [disjoint_left,mem_Ioo];omega
    rw [h₃,sum_insert (by simp),sum_union hd,ih _ h₁,ih _ h₂,silver,height,hm,pow_succ]
    have hr' := zero_lt_one.trans hr
    field_simp
    linear_combination -rho^m * rho_sq

theorem sideSums : sideClaim := by
  intro v hv m he
  have hd : 2^m ∣ v := (padicValNat_dvd_iff_le hv.ne').mpr he.ge
  have hl := Nat.le_of_dvd hv hd
  have hh := alignedSum m (v-2^m) (Nat.dvd_sub hd (dvd_refl _))
  rw [Nat.sub_add_cancel hl] at hh
  exact ⟨hh,alignedSum m v hd⟩

theorem sideAsymptotic : sideLimit := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hr)
  have h₀ := zero_lt_one.trans hr
  have ht := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub h).div
    (h.add (tendsto_const_nhds (x:=1/rho))) (by positivity)
  rw [sub_zero,zero_add,one_div_one_div] at ht
  apply ht.congr
  intro m
  dsimp [height]
  field_simp

lemma silverMono : Monotone height := by
  intro i j hij
  have hp := zero_lt_one.trans hr
  exact add_le_add_right (div_le_div_of_nonneg_right (pow_le_pow_right₀ hr.le hij) hp.le) _

lemma enoughSteps {k m : ℕ} (hm : m < k) (A : ℝ) (ha : A ≤ height m) :
    ((2^(k-m)-1:ℕ):ℝ) ≤ N (schedule k) (fun i => if i.val = 2^k-1 then 1 else 0) A := by
  let n := 2^k-1
  let w : Time n → ℝ := fun i => if i.val = n then 1 else 0
  let D : Data := ⟨n,schedule k,w,1,1⟩
  have hN : N (schedule k) w A = num (List.ofFn (schedule k)) A := by
    unfold N expectation
    rw [sum_eq_single (Fin.last n)]
    · simp [w,count,num,n,List.take_of_length_le]
    · intro i _ hi
      simp [w,show i.val ≠ n from fun h => hi (Fin.ext h)]
    · simp
  have hc := countEq D n le_rfl A
  rw [show (List.ofFn D.h).take n = List.ofFn (schedule k) by simp [D]] at hc
  change _ ≤ N (schedule k) w A
  rw [hN,hc]
  let I := Icc 1 (2^(k-m)-1)
  have hp : 0 < 2^m := by positivity
  have hd : ∀ i ∈ I, 2^m*i ∈ Icc 1 n := by
    intro i hi
    obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
    have hp' : 0 < 2^(k-m) := by positivity
    have he := Nat.mul_lt_mul_of_pos_left (show i < 2^(k-m) by omega) hp
    rw [← pow_add,Nat.add_sub_of_le hm.le] at he
    exact mem_Icc.mpr ⟨Nat.mul_pos hp hi,by unfold n;omega⟩
  have he (i : ℕ) (hi : i ∈ I) : tagCount (D.b (2^m*i)) A = 1 := by
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp (hd i hi)
    have hg : 2^m*i-1 < (List.ofFn D.h).length := by rw [List.length_ofFn];change _ < n;omega
    have he : D.b (2^m*i) = silver (2^m*i) := by
      rw [Data.b,if_neg (by omega),List.getElem?_eq_getElem hg,Option.getD_some,List.getElem_ofFn]
      change silver (2^m*i-1+1) = _
      rw [Nat.sub_add_cancel hi₀]
    rw [he,tagCount,if_pos]
    exact ha.trans (silverMono ((padicValNat_dvd_iff_le (by omega : 2^m*i ≠ 0)).mp (dvd_mul_right _ _)))
  have hf : I.image (fun i => 2^m*i) ⊆ Icc 1 n := image_subset_iff.mpr hd
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun j => tagCount (D.b j) A) hf
    (by intros;unfold tagCount;split <;> norm_num))
  rw [sum_image (by intro i _ j _ hij;exact Nat.eq_of_mul_eq_mul_left hp hij)]
  rw [sum_congr rfl he]
  simp [I,Nat.card_Icc]

theorem frequency : countClaim := by
  refine ⟨1/8,by norm_num,?_⟩
  intro k A ha hex
  obtain ⟨i,hi⟩ := hex
  let v := i.val+1
  have hv : 0 < v := by unfold v;omega
  have hv' : v < 2^k := by unfold v;omega
  have hvd := (silverFormula v hv).1
  have hx : ∃ m : ℕ, A ≤ height m := ⟨padicValNat 2 v,hi⟩
  let m := Nat.find hx
  have hm : m < k := by
    apply lt_of_le_of_lt (show m ≤ padicValNat 2 v from Nat.find_min' hx hi)
    by_contra! hk
    have he := Nat.le_of_dvd hv hvd
    have := pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hk
    omega
  apply le_trans _ (enoughSteps hm A (Nat.find_spec hx))
  have hp := zero_lt_one.trans_le ha
  have ht := one_le_rpow ha r_pos.le
  have hq := zero_lt_one.trans hr
  have hu : (2:ℝ)^m ≤ 4*A^r := by
    by_cases hh : m < 2
    · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hh.le).trans (by linarith)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hh)
    have hlow := Nat.find_min hx (show j+1 < m by omega)
    change ¬ A ≤ 1+rho^(j+1)/rho at hlow
    rw [pow_succ,mul_div_cancel_right₀ _ hq.ne'] at hlow
    have hA : rho^j ≤ A := by linarith
    have hh' := rpow_le_rpow (pow_nonneg hq.le j) hA r_pos.le
    rw [← rpow_natCast_mul hq.le,mul_comm,rpow_mul_natCast hq.le,rho_r] at hh'
    rw [hj,pow_add]
    linarith
  have hv'' : 2 ≤ (2:ℕ)^(k-m) := by
    simpa using pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 1 ≤ k-m by omega)
  have he : 2 ≤ (2:ℝ)^(k-m) := by exact_mod_cast hv''
  have hn : 1 ≤ (2:ℕ)^k := one_le_pow₀ (by decide)
  rw [Nat.cast_sub hn,Nat.cast_sub (by omega : 1 ≤ (2:ℕ)^(k-m)),Nat.cast_one,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat, rpow_neg hp.le,← div_eq_mul_inv,
    div_le_iff₀ (rpow_pos_of_pos hp _)]
  have he' : (2:ℝ)^k = 2^m*2^(k-m) := by rw [← pow_add,Nat.add_sub_of_le hm.le]
  rw [he']
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : (0:ℝ) ≤ 2^(k-m)),
    mul_le_mul_of_nonneg_right he (rpow_pos_of_pos hp r).le]

end
end Manuscript.Outline

namespace Manuscript.Outline
noncomputable section
open Real Filter Topology Finset Upper MeasureTheory
open scoped Classical

variable {D : Data} {S : Finset ℕ} {i v j : ℕ} {a b : ℝ}

def cell (s h x : ℝ) := gamma*s^r-x^r*log (s/h)
def pot0 (D : Data) (S : Finset ℕ) (y : ℝ) :=
  gamma*powerSum D S - (X y)^r*logSum D S
def moving0 (D : Data) (i : ℕ) (y : ℝ) := (X y)^r*logSum D (above D i y)

/-- Setting P = 0 in (4.4) gives the special case used to explain Section 5 in Section 2.
Taking the prefix ending at σ leaves the preceding cut k unchanged. -/
theorem zeroRegularizer (D : Data) (y : ℝ) :
    F0 D y = X y ^ r * D.avg (fun i =>
      ∑ j ∈ (cuts D y).filter (· ≤ i),
        log ((sumPos D (prev (cuts D y) j) j + 0) / D.b j)) ∧
    U0 D y = U D y := by
  constructor
  · simp only [add_zero]
    unfold F0
    congr 1
    unfold Data.avg expectation logSum
    apply sum_congr rfl
    intro i _
    have hi := Nat.le_of_lt_succ i.isLt
    dsimp only
    rw [rightCuts D hi]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [rightPrev hi (show j ∈ right D i.val y from hj)]
    rfl
  · rw [uEq, U0, ← avgMul]
    rfl

lemma cellBound {s h x : ℝ} (hs : 0 < s) (hx : 0 < x) (hh : x ≤ h) :
    p*x^r ≤ cell s h x := by
  have ht := (log_le_log (div_pos hs (hx.trans_le hh))
    (div_le_div_of_nonneg_left hs.le hx hh)).trans (scaledLog (div_pos hs hx))
  rw [div_rpow hs.le hx.le] at ht
  have he := mul_le_mul_of_nonneg_left ht (rpow_pos_of_pos hx r).le
  rw [mul_left_comm _ p,mul_sub,mul_div_cancel₀ _ (rpow_pos_of_pos hx r).ne'] at he
  unfold cell
  linarith [mul_le_mul_of_nonneg_right gamma_gt.le (rpow_pos_of_pos hs r).le]

lemma cellMerge {s t h u : ℝ} (hs : 0 < s) (ht : 0 < t) (hh : 0 < h) (hu : 0 < u) :
    cell (s+h+t) u h ≤ cell t u h + cell s h h := by
  have he := changeAtSilver.1 (s/h) (t/h) (div_pos hs hh) (div_pos ht hh)
  unfold slack at he
  rw [show (s/h+t/h+1)/(s/h*(t/h)) = ((s+h+t)/u)/(t/u)/(s/h) by field_simp;ring,
    log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    show s/h+t/h+1=(s+h+t)/h by field_simp;ring,div_rpow (by positivity) hh.le,
    div_rpow hs.le hh.le,div_rpow ht.le hh.le] at he
  have hh' := rpow_pos_of_pos hh r
  field_simp at he
  unfold cell
  linarith

lemma asCells (D : Data) (S : Finset ℕ) (a : ℝ) :
    pot0 D S a = ∑ j ∈ S, cell (sumPos D (prev S j) j) (D.b j) (X a) := by
  simp only [pot0,powerSum,logSum,cell,mul_sum,sum_sub_distrib]

set_option maxHeartbeats 800000 in
lemma eraseCut (hi : i ≤ D.n) (h : state D i v S) (hs : valid D S)
    (he : X a = D.b v) : valid D (S.erase v) ∧ pot0 D (S.erase v) a ≤ pot0 D S a := by
  have hv := mem_Icc.mp ((h.2 v).mp h.1).1
  have ht := after_gt (D:=D) (hv.2.trans hi)
  have hp := (exp_pos _).trans_eq he
  have h₁ := hs v h.1
  have hm := Back.splitMass D (mem_Ioo.mpr ⟨prevLt S hv.1, ht⟩) hp
  have eq := changePrev hi h
  rw [← previous hi h] at eq
  constructor
  · intro j hj
    by_cases hu : j = afterCut D v
    · subst j
      have h₂ := hs _ (mem_erase.mp hj).2
      rw [eq.1] at h₂
      rw [eq.2,hm]
      positivity
    rw [otherPrev hi h hj hu]
    exact hs j (mem_erase.mp hj).2
  rw [asCells,asCells,← add_sum_erase S _ h.1,← sub_le_iff_le_add,← sum_sub_distrib]
  have hz (j : ℕ) (hj : j ∈ S.erase v) (hu : j ≠ afterCut D v) :
      cell (sumPos D (prev (S.erase v) j) j) (D.b j) (X a) -
        cell (sumPos D (prev S j) j) (D.b j) (X a) = 0 := by rw [otherPrev hi h hj hu,sub_self]
  by_cases hu : afterCut D v ≤ i
  · have h₂ := hs _ (mem_erase.mp (afterMem hi h hu)).2
    rw [eq.1] at h₂
    rw [sum_eq_single_of_mem _ (afterMem hi h hu) hz,eq.1,eq.2,hm,he,sub_le_iff_le_add,add_comm (cell _ _ _) (cell _ _ _)]
    exact cellMerge h₁ h₂ hp (hp.trans (next_val (hu.trans hi)))
  rw [sum_eq_zero (fun j hj => hz j hj (ne_of_lt
    ((mem_Icc.mp ((h.2 _).mp (mem_erase.mp hj).2).1).2.trans_lt (not_le.mp hu))))]
  exact (mul_nonneg p_pos.le (rpow_pos_of_pos (exp_pos a) r).le).trans (cellBound h₁ (exp_pos _) he.le)

lemma between (h : active D i a S) (hab : a ≤ b) (hle : ∀ j ∈ S, X b ≤ D.b j) :
    IntervalIntegrable (moving0 D i) volume a b ∧
    pot0 D S b + r*(∫ y in a..b, moving0 D i y) = pot0 D S a := by
  have he : (fun y => exp (y*r)*logSum D S) =ᵐ[volume.restrict (Set.uIoc a b)] moving0 D i := by
    rw [Set.uIoc_of_le hab]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (volume.ae_ne b)] with y hy hn
    have hs : S = above D i y := by
      ext j
      exact ⟨fun hj => mem_filter.mpr ⟨(mem_filter.mp (h.2.1 hj)).1,
        (exp_lt_exp.mpr (hy.2.lt_of_ne hn)).trans_le (hle j hj)⟩,fun hj =>
        h.1 (mem_filter.mpr ⟨(mem_filter.mp hj).1,(exp_lt_exp.mpr hy.1).trans (mem_filter.mp hj).2⟩)⟩
    rw [moving0,hs,scaleExp]
  refine ⟨(Continuous.intervalIntegrable (u:=fun y => exp (y*r)*logSum D S) (by fun_prop) _ _).congr_ae he,?_⟩
  rw [← intervalIntegral.integral_congr_ae_restrict he,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_mul_right exp r_pos.ne',integral_exp,smul_eq_mul,
    pot0,pot0,scaleExp,scaleExp]
  have := r_pos
  field_simp
  ring

end
end Manuscript.Outline

namespace Manuscript.Outline
noncomputable section
open Real Filter Topology Finset Upper MeasureTheory
open scoped Classical
variable {D : Data} {S : Finset ℕ} {i : ℕ} {a b : ℝ}

lemma tied (hi : i ≤ D.n) (h : active D i b S) (hs : valid D S) :
    pot0 D (above D i b) b ≤ pot0 D S b := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hh : S ⊆ right D i b
    · exact le_of_eq (congrArg (fun T => pot0 D T b) (Subset.antisymm h.1 hh))
    obtain ⟨j,hj,hj'⟩ := not_subset.mp hh
    have he := mem_filter.mp (h.2.1 hj)
    have h₁ : D.b j ≤ X b := le_of_not_gt fun hx => hj' (mem_filter.mpr ⟨he.1,hx⟩)
    obtain ⟨v,hv,hl,_,he',h'⟩ := earliest (b:=b+1) h j hj
      (h₁.trans_lt (exp_lt_exp.mpr (by linarith)))
    have h₂ : D.b v ≤ X b :=
      (((hv.2 j).mp hj).2.elim LT.lt.le (fun hh => hh.1.le)).trans h₁
    have heq := le_antisymm (exp_le_exp.mp (he'.trans_le h₂)) hl
    rw [heq] at he' h'
    obtain ⟨hu,ht⟩ := eraseCut hi hv hs he'
    exact (ih _ (erase_ssubset hv.1) h' hu).trans ht

lemma sweep (hi : i ≤ D.n) (hab : a < b) (h : active D i a S) :
    IntervalIntegrable (moving0 D i) volume a b ∧
    (valid D S → valid D (left D i b) ∧
      pot0 D (left D i b) b + r*(∫ y in a..b, moving0 D i y) ≤ pot0 D S a) := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    by_cases he : ∀ j ∈ S, X b ≤ D.b j
    · rw [← solid h hab he]
      obtain ⟨hc,hc'⟩ := between h hab.le he
      exact ⟨hc,fun q => ⟨q,hc'.le⟩⟩
    push Not at he
    obtain ⟨j,hj,hj'⟩ := he
    obtain ⟨v,hv,hl,hr,he',h'⟩ := earliest h j hj hj'
    obtain ⟨hc,hc'⟩ := between h hl (fun j hj => he'.trans_le
      (((hv.2 j).mp hj).2.elim LT.lt.le (fun hh => hh.1.le)))
    obtain ⟨hd,hd'⟩ := ih _ (erase_ssubset hv.1) hr h'
    refine ⟨hc.trans hd,fun hs => ?_⟩
    obtain ⟨hu,ht⟩ := eraseCut hi hv hs he'
    refine ⟨(hd' hu).1,?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hc hd]
    linarith only [hc',ht,(hd' hu).2]

lemma avgSupport {f g : ℕ → ℝ} (hw : law D.w)
    (h : ∀ i : Time D.n, 0 < D.w i → f i.val ≤ g i.val) : D.avg f ≤ D.avg g := by
  unfold Data.avg expectation
  apply sum_le_sum
  intro i _
  rcases (hw.1 i).eq_or_lt with he|he
  · simp [← he]
  exact mul_le_mul_of_nonneg_left (h i he) he.le

lemma initial (hw : law D.w) : U0 D 0 ≤ gamma*D.n := by
  rw [U0,← avgMul]
  apply le_trans _ (avgConst hw (gamma*D.n)).le
  apply avgSupport hw
  intro i _
  have h := baseBound D 0 (Nat.le_of_lt_succ i.isLt)
  rw [X,exp_zero,one_rpow,mul_one] at h
  exact h

lemma compare (hw : law D.w) (hab : a < b) (hp : ∀ y ∈ Set.Ioo a b, 0 ≤ F0 D y)
    (hs : ∀ i : Time D.n, 0 < D.w i → valid D (above D i.val a)) :
    D.avg (fun i => pot0 D (left D i b) b) ≤ U0 D a - F0 D a := by
  have hf : F0 D = fun y => D.avg (fun i => moving0 D i y) := by
    ext y;unfold F0 moving0;rw [avgMul]
  obtain ⟨hi,he⟩ := avgIntegral D (moving0 D)
    (fun i hi => (sweep hi hab (rightActive D i a)).1)
  have h₀ := intervalIntegral.integral_mono_on_of_le_Ioo hab.le
    (intervalIntegrable_const (c:=(0:ℝ))) hi (fun y hy => by rw [hf] at hp;exact hp y hy)
  rw [intervalIntegral.integral_const,smul_zero,he] at h₀
  apply le_trans (le_add_of_nonneg_right (mul_nonneg r_pos.le h₀))
  rw [U0,F0,← avgMul,← avgMul,← avgMul,← avgSum,← avgDiff]
  apply avgSupport hw
  intro i h
  exact ((sweep (Nat.le_of_lt_succ i.isLt) hab (rightActive D i.val a)).2 (hs i h)).2

lemma descending (hw : law D.w) (hp : ∀ y ∈ Set.Ico 0 (log D.H), 0 ≤ F0 D y)
    (hs : ∀ y ∈ Set.Ico 0 (log D.H), ∀ i : Time D.n, 0 < D.w i → valid D (above D i.val y)) :
    AntitoneOn (fun y => U0 D y - F0 D y) (Set.Ico 0 (log D.H)) := by
  intro a ha b hb hab
  change U0 D b - F0 D b ≤ U0 D a - F0 D a
  rcases hab.eq_or_lt with rfl|hl
  · exact le_rfl
  apply le_trans _ (compare hw hl (fun y hy =>
    hp y ⟨ha.1.trans hy.1.le,hy.2.trans hb.2⟩) (hs a ha))
  rw [U0,F0,← avgMul,← avgMul,← avgDiff]
  apply avgSupport hw
  intro i hi
  have h : active D i.val b (left D i.val b) := by
    refine ⟨(rightActive D i.val b).2.1,Subset.rfl,?_⟩
    intro j hj u hu hju
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hu).1,
      (mem_Icc.mp hu).2.trans (mem_Icc.mp (mem_filter.mp hj).1).2⟩,
      (mem_filter.mp hj).2.trans_eq hju⟩
  have hi' := Nat.le_of_lt_succ i.isLt
  exact tied hi' h (((sweep hi' hl (rightActive D i.val a)).2 (hs a ha i hi)).1)

lemma terminal (hw : law D.w) (hH : 1 < D.H)
    (hs : ∀ i : Time D.n, 0 < D.w i → valid D (above D i.val 0)) :
    p*D.H^r*N D.h D.w D.H ≤ D.avg (fun i => pot0 D (left D i (log D.H)) (log D.H)) := by
  have hh := log_pos hH
  have he : X (log D.H) = D.H := exp_log (zero_lt_one.trans hH)
  conv_lhs => rw [← he,← meanCard,← avgMul]
  apply avgSupport hw
  intro i hi
  have hv := ((sweep (Nat.le_of_lt_succ i.isLt) hh (rightActive D i.val 0)).2 (hs i hi)).1
  rw [mul_comm,← nsmul_eq_mul,← sum_const,asCells]
  apply sum_le_sum
  intro j hj
  exact cellBound (hv _ hj) (exp_pos _) (mem_filter.mp hj).2

theorem monotonicity : outlineBound := by
  intro D hw hH _ hp hs
  have hh := log_pos hH
  have hz : (0:ℝ) ∈ Set.Ico 0 (log D.H) := ⟨le_rfl,hh⟩
  have ht := compare hw hh (fun y hy => hp y ⟨hy.1.le,hy.2⟩) (hs 0 hz)
  exact ⟨descending hw hp hs,(terminal hw hH (hs 0 hz)).trans (ht.trans (sub_le_self _ (hp 0 hz))),
    initial hw⟩
end
end Manuscript.Outline

namespace Manuscript.Outline
noncomputable section
open Real Filter Topology Finset MeasureTheory
open scoped Classical
open Kernel

lemma logPrefixInt {n : ℕ} (h : Fin n → ℝ) (w : Time n → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t => prefixSum h w (fun u => log |1-t*u|)) volume a b := by
  have hi (l : List ℝ) : IntervalIntegrable (fun t => (l.map fun u => log |1-t*u|).sum) volume a b := by
    induction l with
    | nil => simp
    | cons u l ih =>
      simp only [List.map_cons,List.sum_cons]
      simpa only [log_abs] using (affineLog u a b).add ih
  have ht (i : Time n) (_ : i ∈ univ) := (hi ((List.ofFn h).take i.val)).const_mul (w i)
  simpa only [sum_fn,prefixSum,expectation] using! IntervalIntegrable.sum univ ht

lemma meanFromCount (hc : CountBound) : averageClaim := by
  obtain ⟨B,hB,hc⟩ := hc
  obtain ⟨Q,hQ,hq⟩ := quadraticAverage
  have hr := sub_pos.mpr r_lt_one
  refine ⟨2*Q*B*2^r/(1-r),by positivity,?_⟩
  intro κ hk ε he he' n hn h w hw
  have hk' : 0 < κ := by linarith
  have hk₁ : 1 ≤ κ := by linarith
  have hw' : random κ 1 h w :=
    ⟨hw.1,fun u => (hw.2 u).trans (mul_le_mul_of_nonneg_right he' (sq_nonneg _))⟩
  have hN := hc κ hk₁ n hn h w hw'
  have ha : 0 < κ/2 := by positivity
  have hb : 1 ≤ κ/2 := by linarith
  have hu : κ/2 ≤ κ := by linarith
  have ht := integratedWeight (h:=h) (w:=w) (B:=B*n) ha
    (fun u h₀ h₁ => hN u h₀ (h₁.trans hu))
  have hh := (hq κ hk₁ ε he he' n h w hw (κ/2) hb hu).1.trans
    (mul_le_mul_of_nonneg_left ht (by positivity))
  have h0 : 0 < 1/κ := by positivity
  have hd : 1/κ ≤ 2/κ := by gcongr;norm_num
  have h₂ : 2/κ ≤ 1 := (div_le_one hk').mpr hk
  let f := fun t => prefixSum h w (fun u => log |1-t*u|)
  let g := fun t => charge h w t/t
  have hi : IntervalIntegrable f volume (1/κ) (2/κ) := logPrefixInt h w _ _
  have hj : IntervalIntegrable g volume (1/κ) (2/κ) :=
    totalInt h w expense h0 hd (fun b => expenseInt b _ _)
  have eq : quadraticMean h w κ = κ * ∫ t in 1/κ..2/κ, f t := by
    unfold quadraticMean
    congr 1
    apply intervalIntegral.integral_congr_ae_restrict
    rw [Set.uIoc_of_le hd]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (nonzeroAE h)] with t htm hne
    exact (Reduction.jensenChain hk₁ he hw t ⟨htm.1.le,htm.2.trans h₂⟩ hne).1.symm
  rw [eq]
  constructor
  · have hb' := intervalIntegral.integral_mono_ae_restrict hd hi.neg (hj.const_mul (2/κ)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht'
      have hp := h0.trans_le ht'.1
      have h₁ := (lossLower h w hw.1 t hp).1.trans (lossLower h w hw.1 t hp).2
      have hg : 0 ≤ g t := by
        apply div_nonneg _ hp.le
        refine le_trans ?_ (lossLower h w hw.1 t hp).2
        unfold prefixSum expectation
        apply sum_nonneg
        intro i _
        apply mul_nonneg (hw.1.1 i)
        apply List.sum_nonneg
        intro x hx
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hx
        exact le_max_left _ _
      exact h₁.trans ((mul_div_cancel₀ (charge h w t) hp.ne').symm.le.trans
        (by exact mul_le_mul_of_nonneg_right ht'.2 hg)))
    simp only [Pi.neg_apply] at hb'
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at hb'
    rw [show 1/(κ/2)=2/κ by field_simp] at hh
    have h₃ := mul_le_mul_of_nonneg_left (hb'.trans (mul_le_mul_of_nonneg_left hh (by positivity))) hk'.le
    rw [rpow_sub ha,rpow_one,div_rpow hk'.le (by norm_num)] at h₃
    have h₄ := rpow_pos_of_pos hk' r
    have h₅ := rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) r
    rw [rpow_neg hk'.le]
    field_simp at h₃ ⊢
    linarith
  have h₃ := intervalIntegral.integral_mono_ae_restrict hd hi
    (intervalIntegrable_const (c:=-log (1/ε)/2)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (nonzeroAE h)] with t htm hne
      obtain ⟨ha',hb',hc'⟩ := Reduction.jensenChain hk₁ he hw t ⟨htm.1,htm.2.trans h₂⟩ hne
      exact ha'.le.trans (hb'.trans hc'))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h₃
  apply (mul_le_mul_of_nonneg_left h₃ hk'.le).trans_eq
  field_simp
  <;> ring

end
end Manuscript.Outline

namespace Manuscript
noncomputable section
open Real Filter Topology Finset MeasureTheory
open scoped Classical InnerProductSpace
theorem outlineJensen : logOne := by
  intro κ _ n h w hw u ho hx
  let q (i : Time n) := relative (κ := κ) h u i
  let m := expectation w fun i => q i ^ 2
  have hm : m ≤ 1 := normalizedMoment hw u ho hx
  refine ⟨hm, ?_⟩
  by_cases hzero : ∃ i, 0 < w i ∧ q i = 0
  · exact .inl hzero
  right
  have hn : ∀ i, 0 < w i → q i ≠ 0 := fun i hi he => hzero ⟨i,hi,he⟩
  have hp : 0 < m := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < w i := by
      by_contra! hneg
      have := sum_nonpos (s := univ) (fun i _ => hneg i)
      linarith [hw.1.2]
    apply lt_of_lt_of_le (mul_pos hi (sq_pos_of_ne_zero (hn i hi)))
    exact single_le_sum (f := fun j => w j * q j ^ 2)
      (fun j _ => mul_nonneg (hw.1.1 j) (sq_nonneg _)) (mem_univ i)
  refine ⟨?_, div_nonpos_of_nonpos_of_nonneg (log_nonpos hp.le hm) (by norm_num)⟩
  have hd : expectation w (fun i => q i^2/m) ≤ 1 := by
    simp only [expectation, ← mul_div_assoc, ← sum_div]
    exact (div_le_one hp).mpr le_rfl
  have hj := jensenLog hw.1 (fun i hi => div_pos (sq_pos_of_ne_zero (hn i hi)) hp) hd
  have he : expectation w (fun i => log (q i ^ 2 / m)) =
      expectation w (fun i => log (q i)) * 2 - log m := by
    unfold expectation
    conv_rhs => rhs; rw [← one_mul (log m), ← hw.1.2, sum_mul]
    rw [sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rcases (hw.1.1 i).eq_or_lt with hi|hi
    · simp [← hi]
    dsimp only
    rw [log_div (pow_ne_zero _ (hn i hi)) hp.ne', log_pow]
    push_cast
    ring
  rw [he] at hj
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (sub_nonpos.mp hj)

namespace Outline

theorem quadraticBounds : averageClaim := meanFromCount countByContradiction

theorem firstEight :
    (List.range 8).map (fun i => silver (i+1)) =
      [√2,2,√2,2+√2,√2,2,√2,4+2*√2] := by
  have val (i m : ℕ) (hp : 0 < i) (h : 2^m ∣ i) (h' : ¬2^(m+1) ∣ i) :
      padicValNat 2 i = m := by
    rw [padicValNat_dvd_iff_le hp.ne'] at h h'
    omega
  have h0 : height 0 = √2 := by
    have hp := zero_lt_one.trans hr
    rw [height,pow_zero]
    field_simp
    unfold rho
    nlinarith [sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have h1 : height 1 = 2 := by rw [height,pow_one,div_self (by linarith [hr] : rho ≠ 0)];norm_num
  have h2 : height 2 = 2+√2 := by
    rw [height,sq,mul_div_cancel_right₀ _ (zero_lt_one.trans hr).ne',rho];ring
  have h3 : height 3 = 4+2*√2 := by
    rw [height,pow_succ,mul_div_cancel_right₀ _ (zero_lt_one.trans hr).ne',rho_sq,rho];ring
  change [silver 1,silver 2,silver 3,silver 4,silver 5,silver 6,silver 7,silver 8] = _
  simp only [silver,val 1 0 (by decide) (by decide) (by decide),val 2 1 (by decide) (by decide) (by decide),
    val 3 0 (by decide) (by decide) (by decide),val 4 2 (by decide) (by decide) (by decide),
    val 5 0 (by decide) (by decide) (by decide),val 6 1 (by decide) (by decide) (by decide),
    val 7 0 (by decide) (by decide) (by decide),val 8 3 (by decide) (by decide) (by decide),h0,h1,h2,h3]

theorem harmonicDivergence : Tendsto (fun u : ℝ => ∫ y in (1:ℝ)..u, 1/y) atTop atTop := by
  apply tendsto_log_atTop.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with u hu
  rw [integral_one_div (by rw [Set.uIcc_of_le hu];intro h;linarith [h.1]),div_one]

theorem dominates (c C : ℝ) (hc : 0 < c) :
    ∀ᶠ y : ℝ in atTop, C/y < c*y^((-4:ℝ)/5) := by
  have h := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/5)
  filter_upwards [h.eventually (eventually_gt_atTop (C/c)),eventually_gt_atTop (0:ℝ)] with y hy hp
  rw [div_lt_iff₀ hp,mul_assoc,← rpow_add_one hp.ne',show (-4:ℝ)/5+1=1/5 by norm_num,mul_comm]
  exact (div_lt_iff₀ hc).mp hy

theorem cutAt {D : Data} {v : ℕ} (hv : v ∈ Icc 1 D.n) (hp : 0 < D.b v) (y : ℝ) :
    v ∈ cuts D y ↔ y < log (D.b v) := by rw [cuts,mem_filter,and_iff_right hv,lt_log_iff_exp_lt hp];rfl

theorem splitPower {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h) :
    h^r*((a+b+1)^r-a^r-b^r) = (a*h+h+b*h)^r-(a*h)^r-(b*h)^r := by
  rw [show a*h+h+b*h=(a+b+1)*h by ring,mul_rpow (by positivity) hh.le,mul_rpow ha hh.le,
    mul_rpow hb hh.le];ring

theorem fixedDerivative (D : Data) (i : ℕ) (S : Finset ℕ) (y : ℝ) (he : ∀ᶠ z in 𝓝 y, above D i z = S) :
    HasDerivAt (moving0 D i) (r*moving0 D i y) y := by
  have hd := (((hasDerivAt_id' y).mul_const r).exp).mul_const (logSum D S)
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun z => exp (z*r)*logSum D S)
  · rw [moving0,he.self_of_nhds,Upper.scaleExp]
    convert! hd using 1
    ring
  filter_upwards [he] with z hz
  rw [moving0,hz,Upper.scaleExp]

theorem ratioTelescope (S : Finset ℕ) (σ : ℕ) (x m h : ℕ → ℝ)
    (hx : ∀ i, 0 < x i) (hm : ∀ i ∈ S, 0 < m i) (hh : ∀ i ∈ S, 0 < h i)
    (hr : ∀ i ∈ S, h i / m i ≤ x i / x (prev S i)) :
    log (x σ / x (S.sup id)) - log (x σ / x 0) ≤ ∑ i ∈ S, log (m i / h i) := by
  rw [log_div (hx _).ne' (hx _).ne',log_div (hx _).ne' (hx _).ne',
    show log (x σ)-log (x (S.sup id))-(log (x σ)-log (x 0)) =
      -(log (x (S.sup id))-log (x 0)) by ring,← Chain.sumDiff S σ (fun i => log (x i)),← sum_neg_distrib]
  apply sum_le_sum
  intro i hi
  have hu := log_le_log (div_pos (hh i hi) (hm i hi)) (hr i hi)
  rw [log_div (hh i hi).ne' (hm i hi).ne',log_div (hx _).ne' (hx _).ne'] at hu
  rw [log_div (hm i hi).ne' (hh i hi).ne']
  linarith

theorem ratioAverage {D : Data} (hw : law D.w) (x : ℕ → ℝ) (hx : ∀ i, 0 < x i)
    (h : D.avg (fun i => (x i/x 0)^2) ≤ 1)
    (S : ℕ → Finset ℕ) (m : ℕ → ℕ → ℝ) (hm : ∀ i : Time D.n, 0 < D.w i → ∀ j ∈ S i, 0 < m i j)
    (hh : ∀ i : Time D.n, 0 < D.w i → ∀ j ∈ S i, 0 < D.b j)
    (hr : ∀ i : Time D.n, 0 < D.w i → ∀ j ∈ S i, D.b j / m i j ≤ x j / x (prev (S i) j)) :
    D.avg (fun i => log (x i / x ((S i).sup id))) ≤
      D.avg (fun i => ∑ j ∈ S i, log (m i j / D.b j)) := by
  have hn := jensenLog (f:=fun i => (x i.val/x 0)^2) hw
    (fun _ _ => sq_pos_of_pos (div_pos (hx _) (hx _))) h
  have ht := avgSupport
    (f := fun i => log (x i / x ((S i).sup id)) - log (x i / x 0))
    (g := fun i => ∑ j ∈ S i, log (m i j / D.b j)) hw
    (fun i hi => ratioTelescope (S i) i x (m i) D.b hx (hm i hi) (hh i hi) (hr i hi))
  rw [avgDiff] at ht
  simp_rw [log_pow,Nat.cast_ofNat] at hn
  change D.avg (fun i => 2*log (x i/x 0)) ≤ 0 at hn
  rw [avgMul] at hn
  linarith

/-- The Jensen argument after (2.3) for F₀. Omitting the change after the last cut
sets the expected logarithm on the left of ratioAverage to zero. Adding P ≥ 0 to
each positive S_I can only increase the logarithm in (4.4). -/
theorem nonnegativeF {D : Data} (hw : law D.w) (y : ℝ) (x : ℕ → ℝ)
    (hx : ∀ i, 0 < x i) (h : D.avg (fun i => (x i/x 0)^2) ≤ 1)
    (hs : ∀ i : Time D.n, 0 < D.w i → valid D (above D i y))
    (hr : ∀ i : Time D.n, 0 < D.w i → ∀ j ∈ above D i y,
      D.b j / sumPos D (prev (above D i y) j) j ≤ x j / x (prev (above D i y) j))
    (ht : D.avg (fun i => log (x i / x ((above D i y).sup id))) = 0) :
    0 ≤ F0 D y := by
  have hlog := ratioAverage hw x hx h (fun i => above D i y)
    (fun i j => sumPos D (prev (above D i y) j) j) hs
    (fun _ _ _ hj => (exp_pos _).trans (mem_filter.mp hj).2) hr
  rw [ht] at hlog
  exact mul_nonneg (rpow_pos_of_pos (exp_pos _) _).le hlog

theorem fitInvariant {k j l : ℕ} {a b : Block} {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    {d e : ℕ} (T : Space a.dim →ₗᵢ[ℝ] Space d) (V : Space b.dim →ₗᵢ[ℝ] Space e) :
    fits k j l (Glue.copy a T t).bl (Glue.copy b V s).bl ↔ fits k j l a b := by
  refine ⟨?_,fun h => Glue.fitCopy h T V t s⟩
  intro h i hi u hu
  specialize h i hi u hu
  rw [Glue.dualCopy,Glue.dualCopy] at h
  change ⟪t • T (a.z i),t • T (a.x j)⟫_ℝ * ⟪s • V (b.g u),s • V (b.x j)⟫_ℝ ≤ ‖s • V (b.x j)‖^2*(t^2*a.q i)+‖t • T (a.x j)‖^2*(s^2*b.dual u) ∧
    ⟪t • T (a.g i),t • T (a.x j)⟫_ℝ * ⟪s • V (b.z u),s • V (b.x j)⟫_ℝ ≤ ‖s • V (b.x j)‖^2*(t^2*a.dual i)+‖t • T (a.x j)‖^2*(s^2*b.q u) at h
  simp only [real_inner_smul_left,real_inner_smul_right,
    LinearIsometry.inner_map_map,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,LinearIsometry.norm_map] at h
  constructor <;> apply le_of_mul_le_mul_left _ (by positivity : 0 < t^2*s^2) <;> linarith only [h]
end Outline
end
end Manuscript

namespace Manuscript.Outline
noncomputable section
open Real Filter Topology Finset
open scoped InnerProductSpace Classical

theorem fixedU (D : Data) (y : ℝ)
    (h : ∀ᶠ t in 𝓝 y, ∀ i : Time D.n, above D i.val t = above D i.val y) :
    HasDerivAt (U0 D) 0 y := by
  apply (hasDerivAt_const y (U0 D y)).congr_of_eventuallyEq
  filter_upwards [h] with t ht
  simp only [U0,Data.avg,expectation,ht]

theorem fixedF (D : Data) (y : ℝ)
    (h : ∀ᶠ t in 𝓝 y, ∀ i : Time D.n, above D i.val t = above D i.val y) :
    HasDerivAt (F0 D) (r*F0 D y) y := by
  let C := D.avg (fun i => logSum D (above D i y))
  have hd := (((hasDerivAt_id' y).mul_const r).exp).mul_const C
  apply HasDerivAt.congr_of_eventuallyEq (f:=fun z => exp (z*r)*C)
  · rw [F0,Upper.scaleExp]
    convert! hd using 1
    unfold C
    ring
  filter_upwards [h] with z hz
  simp only [F0,Upper.scaleExp,C,Data.avg,expectation,hz]

theorem scalarPrimitive (κ η : ℝ) :
    ∃ f : ℝ → ℝ, ∀ x, HasDerivAt f (slope κ η x) x := by
  refine ⟨fun x => ∫ t in (0:ℝ)..x, slope κ η t,fun x => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right ((slopeCont κ η).intervalIntegrable _ _)
    (slopeCont κ η).aestronglyMeasurable.stronglyMeasurableAtFilter
    (slopeCont κ η).continuousAt

theorem clippedPrimitive : ∃ f : ℝ → ℝ, ∀ x, HasDerivAt f (clipped x) x := by
  have hc : Continuous clipped := by unfold clipped; fun_prop
  refine ⟨fun x => ∫ t in (0:ℝ)..x, clipped t,fun x => ?_⟩
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- The common direction b is the only contribution to a cross inner product. -/
theorem commonAxis {d : ℕ} {x y b : Space d} (hb : b ≠ 0)
    (h : ⟪x - (⟪x,b⟫_ℝ/‖b‖^2) • b,y⟫_ℝ = 0) :
    ⟪x,y⟫_ℝ = ⟪x,b⟫_ℝ * ⟪y,b⟫_ℝ / ‖b‖^2 := by
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm y b] at h
  have := norm_pos_iff.mpr hb
  field_simp at h ⊢
  linarith

/-- Boundary height over the entire domain of the planar set. -/
theorem upperBoundary (Y : ℝ) (hy : 1 < Y) (x : ℝ) (hx : 0 ≤ x)
    (ht : x ≤ alpha Y + √(1+2*alpha Y)) :
    let a := alpha Y
    let h := if x ≤ a then 1 else √((1+a)^2-(x-a)^2)-a
    ∀ z : ℝ, WithLp.toLp 2 ![x,z] ∈ K Y ↔ 0 ≤ z ∧ z ≤ h := by
  intro a h z
  have ha : 0 < a := Arc.alphaPos hy
  change (0 ≤ x ∧ 0 ≤ z ∧ (max (x-a) 0)^2+(z+a)^2 ≤ (1+a)^2) ↔ _
  by_cases e : x ≤ a
  · simp only [h,if_pos e,max_eq_right (sub_nonpos.mpr e),hx,true_and]
    constructor
    · rintro ⟨hz,hr⟩
      exact ⟨hz,by nlinarith⟩
    rintro ⟨hz,hr⟩
    exact ⟨hz,by nlinarith⟩
  simp only [h,if_neg e,max_eq_left (sub_nonneg.mpr (le_of_not_ge e)),hx,true_and]
  apply and_congr_right
  intro hz
  rw [le_sub_iff_add_le]
  have hsq := Real.sq_sqrt (show 0 ≤ 1+2*a by positivity)
  have hq : (x-a)^2 ≤ 1+2*a := by
    change x ≤ a+√(1+2*a) at ht
    nlinarith [Real.sqrt_nonneg (1+2*a)]
  have hr := Real.sq_sqrt (show 0 ≤ (1+a)^2-(x-a)^2 by nlinarith)
  constructor
  · intro hh; exact Real.le_sqrt_of_sq_le (by linarith)
  intro hh
  nlinarith [Real.sqrt_nonneg ((1+a)^2-(x-a)^2)]

end
end Manuscript.Outline
namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical
namespace Glue
variable {D : Data} {k j l m i u : ℕ} {a b c : Block}
variable {d : ℕ} {T : Space a.dim →ₗᵢ[ℝ] Space d} {V : Space b.dim →ₗᵢ[ℝ] Space d} {t : ℝ}
lemma gainCopy (ht : 0 < t) (T : Space a.dim →ₗᵢ[ℝ] Space d) (k j : ℕ) :
    (copy a T t).bl.gain k j = a.gain k j := by
  change log (‖t • T (a.x j)‖/‖t • T (a.x k)‖) = _
  rw [norm_smul,norm_smul,T.norm_map,T.norm_map,mul_div_mul_left _ _ (norm_ne_zero_iff.mpr ht.ne')]
  rfl
end Glue
end
end Manuscript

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
theorem planeDerivative (hw : 1 < W) (κ : ℝ) (x : Plane) :
    HasGradientAt (envelope κ (support W)) (planeGrad κ x (foot W x)) x := by
  change HasGradientAt _ (velocity W κ x) x
  rw [asGradient hw]
  exact Moreau.gradAt (supportAdm hw) x
end Arc
end
end Manuscript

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
theorem curveConcave (hw : 1 < W) (hk : 1 ≤ κ) (hu : path W κ u) (h₀ : positive (u 0)) :
    ConcaveOn ℝ (Set.Ioi 0) (graph u) := by
  refine ⟨convex_Ioi _,?_⟩
  intro a ha b hb p q hp hq he
  have hc := (convex_Ioi (0:ℝ)) ha hb hp hq he
  let z := timeAt u (p • a+q • b)
  have h₁ := tangent hw hk hu h₀ z (timeAt u a)
  have h₂ := tangent hw hk hu h₀ z (timeAt u b)
  have hz : u z 0 = p*a+q*b := timeEq hw hk hu h₀ hc
  change p*u (timeAt u a) 1+q*u (timeAt u b) 1 ≤ u z 1
  rw [timeEq hw hk hu h₀ ha] at h₁
  rw [timeEq hw hk hu h₀ hb] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left h₂ hq,
    congrArg (· * u z 1) he,congrArg (· * (inclination W κ u z*u z 0)) he,
    congrArg (inclination W κ u z * ·) hz]
end Arc
end
end Manuscript
