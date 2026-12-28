-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Core
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

-- Separation and orthogonal direct sums for the random-index reduction.

namespace Manuscript
namespace Reduction
open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000
abbrev AttachmentSpace (V W : Type*) := WithLp 2 (V × W)
def iterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : List ℝ) (g : E → E) (x : E) : E :=
  h.foldl (fun y a => y - a • g y) x

structure Admissible {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (κ : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  strong_convex : ConvexOn ℝ Set.univ (fun x => f x - 1/κ/2 * ‖x‖^2)
  gradient : ∀ x, HasGradientAt f (g x) x
  smooth : ∀ x y, ‖g x - g y‖ ≤ ‖x - y‖

/-- One actual objective, starting point and minimizer in positive finite dimension. -/
structure Instance (κ : ℝ) where
  dimension : ℕ
  f : Space dimension → ℝ
  g : Space dimension → Space dimension
  admissible : Admissible κ f g
  start : Space dimension
  minimizer : Space dimension
  minimal : ∀ x, f minimizer ≤ f x
  distinct : start ≠ minimizer

def distanceError (h : List ℝ) {κ : ℝ} (w : Instance κ) : ℝ :=
  ‖iterate h w.g w.start - w.minimizer‖ ^ 2 / ‖w.start - w.minimizer‖ ^ 2

theorem iterate_cons {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b : ℝ) (h : List ℝ) (g : E → E) (x : E) :
    iterate (b::h) g x = iterate h g (x-b • g x) := rfl

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem exists_euclidean_isometry [FiniteDimensional ℝ V] {x : V} (hx : x ≠ 0) :
    ∃ d : ℕ, Nonempty (V ≃ₗᵢ[ℝ] Space d) := by
  have hd : 0 < Module.finrank ℝ V := Module.finrank_pos_iff_exists_ne_zero.mpr ⟨x,hx⟩
  obtain ⟨d,hdim⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hdim' : Module.finrank ℝ V = d+1 := hdim
  let T : V ≃ₗᵢ[ℝ] Space d := by
    unfold Space
    rw [← hdim']
    exact (stdOrthonormalBasis ℝ V).repr
  exact ⟨d,⟨T⟩⟩

variable {κ : ℝ}
lemma den_pos (w : Instance κ) : 0 < ‖w.start-w.minimizer‖^2 :=
  pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr w.distinct)) _
theorem normalize (w : Instance κ) {a : ℝ} (ha : 0 < a) :
    ∃ v : Instance κ, ‖v.start-v.minimizer‖^2 = a ∧
      ∀ h, ‖iterate h v.g v.start - v.minimizer‖^2 = a * distanceError h w := by
  let s := Real.sqrt (a / ‖w.start-w.minimizer‖^2)
  have hd := den_pos w
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have he : s^2 = a/‖w.start-w.minimizer‖^2 := Real.sq_sqrt (by positivity)
  let T := s⁻¹ • ContinuousLinearMap.id ℝ (Space w.dimension)
  let F := fun x => s^2 * w.f (T x)
  let G := fun x => s • w.g (T x)
  have hT (x) : T (s • x) = x := by
    change s⁻¹ • (s • x) = _
    rw [inv_smul_smul₀ hs.ne']
  have hA : Admissible κ F G := by
    refine ⟨?_,?_,?_⟩
    · have hh := (w.admissible.strong_convex.comp_linearMap T.toLinearMap).smul (sq_nonneg s)
      change ConvexOn ℝ Set.univ (fun x => s^2*(w.f (T x)-1/κ/2*‖T x‖^2)) at hh
      convert! hh using 1
      funext x
      change s^2*w.f (T x)-_ = _
      have hn : ‖T x‖ = s⁻¹ * ‖x‖ := by
        change ‖s⁻¹ • x‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      rw [hn]
      field_simp
    · intro x
      apply hasGradientAt_iff_hasFDerivAt.mpr
      convert! ((w.admissible.gradient (T x)).hasFDerivAt.comp x T.hasFDerivAt).const_mul (s^2) using 1
      ext y
      change inner ℝ (s • w.g (T x)) y = s^2 * inner ℝ (w.g (T x)) (s⁻¹ • y)
      rw [real_inner_smul_left,real_inner_smul_right]
      field_simp
    · intro x y
      unfold G
      rw [← smul_sub,norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      apply (mul_le_mul_of_nonneg_left (w.admissible.smooth (T x) (T y)) hs.le).trans
      rw [← map_sub]
      change s * ‖s⁻¹ • (x-y)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs),← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  have hr (h : List ℝ) (x) : iterate h G (s • x) = s • iterate h w.g x := by
    induction h generalizing x with
    | nil => rfl
    | cons b h ih =>
      rw [iterate_cons,iterate_cons,show G (s • x)=s • w.g x by simp [G,hT],smul_comm b s,← smul_sub,ih]
  have dn (x) : ‖s • x - s • w.minimizer‖^2 = a * (‖x-w.minimizer‖^2/‖w.start-w.minimizer‖^2) := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,he]; ring
  have ha' : ‖s • w.start-s • w.minimizer‖^2 = a := by rw [dn,div_self hd.ne',mul_one]
  have hn : s • w.start ≠ s • w.minimizer := by
    intro heq; rw [heq,sub_self,norm_zero] at ha'; nlinarith
  let v : Instance κ := ⟨w.dimension,F,G,hA,s • w.start,s • w.minimizer,fun x => by
    unfold F; rw [hT]; exact mul_le_mul_of_nonneg_left (w.minimal _) (sq_nonneg s), hn⟩
  refine ⟨v,ha',fun h => ?_⟩
  change ‖iterate h G (s • w.start)-s • w.minimizer‖^2 = _
  rw [hr,dn]
  rfl

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

theorem sum_admissible {f : E → ℝ} {g : E → E} {u : F → ℝ} {v : F → F}
    (hf : Admissible κ f g) (hu : Admissible κ u v) :
    Admissible κ (fun x : AttachmentSpace E F => f x.fst + u x.snd)
      (fun x => WithLp.toLp 2 (g x.fst,v x.snd)) := by
  refine ⟨?_,?_,?_⟩
  · have h1 := hf.strong_convex.comp_linearMap (WithLp.fstₗ 2 ℝ E F)
    have h2 := hu.strong_convex.comp_linearMap (WithLp.sndₗ 2 ℝ E F)
    convert! h1.add h2 using 1
    funext x
    change f x.fst+u x.snd-1/κ/2*‖x‖^2 =
      f x.fst-1/κ/2*‖x.fst‖^2+(u x.snd-1/κ/2*‖x.snd‖^2)
    rw [WithLp.prod_norm_sq_eq_of_L2]; ring
  · intro x
    apply hasGradientAt_iff_hasFDerivAt.mpr
    have h1 := (hf.gradient x.fst).hasFDerivAt.comp x (WithLp.fstL 2 ℝ E F).hasFDerivAt
    have h2 := (hu.gradient x.snd).hasFDerivAt.comp x (WithLp.sndL 2 ℝ E F).hasFDerivAt
    convert! h1.add h2 using 1
  · intro x y
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hf.smooth x.fst y.fst) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (hu.smooth x.snd y.snd) 2)

theorem admissible_isometry [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (T : E ≃ₗᵢ[ℝ] F) {f : E → ℝ} {g : E → E} (hf : Admissible κ f g) :
    Admissible κ (fun y => f (T.symm y)) (fun y => T (g (T.symm y))) := by
  refine ⟨?_,?_,?_⟩
  · simpa [Function.comp_def] using hf.strong_convex.comp_linearMap T.symm.toLinearEquiv.toLinearMap
  · intro y
    apply hasGradientAt_iff_hasFDerivAt.mpr
    convert! (hf.gradient (T.symm y)).hasFDerivAt.comp y T.symm.hasFDerivAt using 1
    ext z
    change inner ℝ (T (g (T.symm y))) z = inner ℝ (g (T.symm y)) (T.symm z)
    simpa using T.inner_map_map (g (T.symm y)) (T.symm z)
  · intro x y
    rw [← map_sub,T.norm_map]
    simpa only [← map_sub,T.symm.norm_map] using hf.smooth (T.symm x) (T.symm y)

theorem mixture (w v : Instance κ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : a+b=1) :
    ∃ z : Instance κ, ∀ h, distanceError h z = a*distanceError h w+b*distanceError h v := by
  obtain ⟨A,hA,eA⟩ := normalize w ha
  obtain ⟨B,hB,eB⟩ := normalize v hb
  let X := AttachmentSpace (Space A.dimension) (Space B.dimension)
  let pair := fun (x : Space A.dimension) (y : Space B.dimension) => WithLp.toLp 2 (x,y)
  let x := pair A.start B.start
  let o := pair A.minimizer B.minimizer
  have hn : ‖x-o‖^2 = 1 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    exact (congrArg₂ (· + ·) hA hB).trans hs
  have hx : x-o ≠ 0 := by intro e; simp [e] at hn
  obtain ⟨d,⟨T⟩⟩ := exists_euclidean_isometry hx
  have hg := admissible_isometry T (sum_admissible A.admissible B.admissible)
  let G := fun y => T (pair (A.g (T.symm y).fst) (B.g (T.symm y).snd))
  have hr (h : List ℝ) (u t) : iterate h G (T (pair u t)) =
      T (pair (iterate h A.g u) (iterate h B.g t)) := by
    induction h generalizing u t with
    | nil => rfl
    | cons c h ih =>
      rw [iterate_cons,show G (T (pair u t)) = T (pair (A.g u) (B.g t)) by
        unfold G; rw [T.symm_apply_apply]; rfl, ← map_smul,← map_sub]
      exact ih (u-c • A.g u) (t-c • B.g t)
  let z : Instance κ := ⟨d,_,G,hg,T x,T o,fun y => by
    rw [T.symm_apply_apply]; exact add_le_add (A.minimal _) (B.minimal _),
    fun he => hx (sub_eq_zero.mpr (T.injective he))⟩
  refine ⟨z,fun h => ?_⟩
  change ‖iterate h G (T (pair A.start B.start))-T o‖^2/‖T x-T o‖^2 = _
  rw [hr,← map_sub,← map_sub,T.norm_map,T.norm_map,hn,div_one,WithLp.prod_norm_sq_eq_of_L2]
  exact congrArg₂ (· + ·) (eA h) (eB h)
theorem separator {ι : Type} [Fintype ι] {A : Set (ι → ℝ)} (ha : A.Nonempty)
    (hc : Convex ℝ A) (hs : ∀ x ∈ A, ∃ i, x i ≤ 0) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ x ∈ A, (∑ i, w i * x i) ≤ 0 := by
  classical
  let B : Set (ι → ℝ) := {x | ∀ i, 0 < x i}
  have hb : Convex ℝ B := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy a b ha hb _ i
    exact add_pos (mul_pos ha (hx i)) (mul_pos hb (hy i))
  have ho : IsOpen B := by
    rw [show B = ⋂ i : ι, {x : ι → ℝ | 0 < x i} by ext; simp [B]]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  have hd : Disjoint B A := by
    apply Set.disjoint_left.mpr
    intro x hx hxA
    obtain ⟨i,hi⟩ := hs x hxA
    exact not_lt_of_ge hi (hx i)
  obtain ⟨f,u,hb',ha'⟩ := geometric_hahn_banach_open hb ho hc hd
  have hclose (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) : f x ≤ u := by
    have ht : Tendsto (fun t : ℝ => f (x + fun _ => t)) (𝓝[>] 0) (𝓝 (f x)) := by
      have he : Continuous (fun t : ℝ => f (x + fun _ => t)) := by fun_prop
      simpa only [show (fun _ : ι => (0:ℝ)) = 0 from rfl,add_zero] using (he.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hb' _ (fun i => add_pos_of_nonneg_of_pos (hx i) ht)).le
  have hu : 0 ≤ u := by simpa using hclose 0 (fun _ => le_rfl)
  let e := fun i : ι => (Pi.single i 1 : ι → ℝ)
  let v := fun i => -f (e i)
  have hv (i : ι) : 0 ≤ v i := by
    apply neg_nonneg.mpr
    by_contra! hp
    let t := (u+1)/f (e i)
    have ht : 0 ≤ t := by unfold t; positivity
    have he := hclose (t • e i) (fun j => by
      simp only [Pi.smul_apply,smul_eq_mul,e,Pi.single_apply]; split <;> positivity)
    rw [map_smul,smul_eq_mul,show t*f (e i)=u+1 by unfold t; field_simp] at he
    linarith
  have he (x : ι → ℝ) : (∑ i, v i * x i) = - f x := by
    have hx : ∑ i, x i • e i = x := by
      ext j
      simp [Finset.sum_apply, e, Pi.single_apply]
    calc
      _ = - f (∑ i, x i • e i) := by
        simp only [v,map_sum,map_smul,smul_eq_mul,← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by rw [hx]
  have hp : 0 < ∑ i, v i := by
    by_contra! h
    have hz : ∀ i, v i = 0 := fun i => le_antisymm
      ((Finset.single_le_sum (s := Finset.univ) (fun j _ => hv j) (Finset.mem_univ i)).trans h) (hv i)
    obtain ⟨x,hx⟩ := ha
    have h1 := hb' (fun _ => 1) (fun _ => zero_lt_one)
    have h2 := ha' x hx
    have h3 := he x
    have h4 := he (fun _ => 1)
    simp [hz] at h3 h4
    linarith
  refine ⟨fun i => v i / ∑ j, v j,fun i => div_nonneg (hv i) hp.le,?_,?_⟩
  · rw [← Finset.sum_div,div_self hp.ne']
  intro x hx
  simp only [div_mul_eq_mul_div,← Finset.sum_div,he]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu.trans (ha' x hx))) hp.le

def instanceOf (u : Trial 1 (1/κ)) (h : u.x ≠ u.o) : Instance κ :=
  ⟨u.d,u.f,u.g,⟨u.cvx,u.reg.1,by simpa using u.reg.2⟩,u.x,u.o,u.opt,h⟩

def toTrial (u : Instance κ) : Trial 1 (1/κ) :=
  ⟨u.dimension,u.f,u.g,u.minimizer,u.start,
    ⟨u.admissible.gradient,by simpa using u.admissible.smooth⟩,u.admissible.strong_convex,u.minimal⟩

lemma stationary (u : Trial 1 (1/κ)) (h : u.x = u.o) (l : List ℝ) :
    iterate l u.g u.x = u.o := by
  have ho : IsLocalMin u.f u.o := Filter.Eventually.of_forall u.opt
  have hg : u.g u.o = 0 := by
    have hf := ho.hasFDerivAt_eq_zero (u.reg.1 u.o).hasFDerivAt
    apply (InnerProductSpace.toDual ℝ (Space u.d)).injective
    rw [map_zero]
    exact hf
  rw [h]
  induction l with
  | nil => rfl
  | cons b l ih => simp [iterate_cons,hg,ih]

theorem randomIndex : RandomIndexClaim := by
  intro κ hk ε he n h hh
  let p := fun (v : Instance κ) (i : Time n) => distanceError ((List.ofFn h).take i.val) v - ε
  have hc : Convex ℝ (Set.range p) := by
    apply convex_iff_forall_pos.mpr
    rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ a b ha hb hs
    obtain ⟨x,hx⟩ := mixture u v ha hb hs
    refine ⟨x,?_⟩
    ext i
    simp only [p,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hx]
    nlinarith only [congrArg (· * ε) hs]
  have ht : ∀ x ∈ Set.range p, ∃ i, x i ≤ 0 := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨i,_,hv⟩ := hh (toTrial v)
    exact ⟨i, sub_nonpos.mpr ((div_le_iff₀ (den_pos v)).mpr hv)⟩
  have hex : ∃ w, law (n:=n) w ∧ ∀ x ∈ Set.range p, (∑ i, w i*x i) ≤ 0 := by
    by_cases hn : (Set.range p).Nonempty
    · obtain ⟨w,hw,hw1,hs⟩ := separator hn hc ht
      exact ⟨w,⟨hw,hw1⟩,hs⟩
    refine ⟨fun i => if i=0 then 1 else 0,⟨fun i => by dsimp; split <;> norm_num,by simp⟩,?_⟩
    exact fun x hx => False.elim (hn ⟨x,hx⟩)
  obtain ⟨w,hw,hs⟩ := hex
  refine ⟨w,hw,?_⟩
  intro u
  by_cases hne : u.x = u.o
  · have ht' (i : Time n) : distSq h u i.val = 0 := by
      change ‖iterate ((List.ofFn h).take i.val) u.g u.x-u.o‖^2 = 0
      simp [stationary u hne]
    simp [expectation,ht',hne]
  let z := instanceOf u hne
  have hu := hs (p z) ⟨z,rfl⟩
  simp only [p,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hw.2,one_mul,
    distanceError,← mul_div_assoc,← Finset.sum_div] at hu
  exact (div_le_iff₀ (den_pos z)).mp (sub_nonpos.mp hu)
end
end Reduction
end Manuscript
