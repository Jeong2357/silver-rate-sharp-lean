-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.ScalarProofs
import Manuscript.Section7.Structure

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open Filter Topology
lemma scalarLimits {κ η h : ℝ} (hk : 1 ≤ κ) (he : 0 ≤ η) (hh : h < κ) :
    let f := fun t => t-h*slope κ η t
    Continuous f ∧ Tendsto f (𝓝 0) (𝓝 0) ∧ Tendsto f atTop atTop := by
  let f := fun t => t-h*slope κ η t
  have hc : Continuous f := continuous_id.sub (continuous_const.mul (slopeCont κ η))
  refine ⟨hc,by simpa [f,slope,he] using hc.tendsto 0,?_⟩
  have hp : 0 < κ := by linarith
  have hq : 0 < 1-h/κ := sub_pos.mpr ((div_lt_one hp).mpr hh)
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (1+η),eventually_ge_atTop ((b+h*(1-1/κ))/(1-h/κ))] with x hx hx'
  have hs : min 1 (max 0 (x-η)) = 1 := min_eq_left (le_max_of_le_right (by linarith))
  have hb := (div_le_iff₀ hq).mp hx'
  dsimp [slope];rw [hs]
  simp only [div_eq_mul_inv] at hb ⊢;linarith

namespace Back
variable {κ η : ℝ} {D : Data} {v k u w : ℕ}

def run (D : Data) (k v : ℕ) (η : ℝ) (ξ : ℕ → ℝ) :=
  ξ (v-1) = 1+η ∧ (∀ i ∈ Ico k v, 0 < ξ i) ∧ ∀ i ∈ Ioo k v,
    ξ i = ξ (i-1) - D.b i*slope D.κ η (ξ (i-1)) ∧
    ∀ x > 0, x-D.b i*slope D.κ η x = ξ i → x ≤ ξ (i-1)

lemma construct (hk : 1 ≤ D.κ) (he : 0 ≤ η) (hv : k < v)
    (h : ∀ i ∈ Ioo k v, D.b i < D.κ) : ∃ ξ, run D k v η ξ := by
  have hkv : k ≤ v-1 := by omega
  induction hkv using Nat.decreasingInduction with
  | self =>
    refine ⟨fun _ => 1+η,rfl,fun _ _ => by linarith,?_⟩
    intro i hi
    have := mem_Ioo.mp hi
    omega
  | of_succ a ha ih =>
    obtain ⟨ξ,h₀,hp,hs⟩ := ih (by omega) (fun i hi => h i (by
      have := mem_Ioo.mp hi;exact mem_Ioo.mpr ⟨by omega,by omega⟩))
    have hv' : a+1 ∈ Ioo a v := mem_Ioo.mpr ⟨by omega,by omega⟩
    obtain ⟨x,hx,heq,hm⟩ := backwardLargest D.κ η (D.b (a+1)) (ξ (a+1)) hk he (h _ hv')
      (hp _ (mem_Ico.mpr ⟨le_rfl,by omega⟩))
    refine ⟨fun i => if i=a then x else ξ i,by simp [show v-1≠a by omega,h₀],?_,?_⟩
    · intro i hi
      obtain ⟨hi₁,hi₂⟩ := mem_Ico.mp hi
      dsimp only
      split
      · exact hx
      exact hp i (mem_Ico.mpr ⟨by omega,hi₂⟩)
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := mem_Ioo.mp hi
    by_cases hi' : i = a+1
    · subst i
      simp only [Nat.succ_ne_self,if_false,Nat.add_sub_cancel,if_true]
      exact ⟨heq.symm,hm⟩
    simp only [if_neg hi₁.ne',if_neg (show i-1 ≠ a by omega)]
    exact hs i (mem_Ioo.mpr ⟨by omega,hi₂⟩)

lemma saturatedAt {x : ℝ} (hx : 1+η ≤ x) :
    slope κ η x = x/κ + (1-1/κ) := by
  rw [slope,max_eq_right (by linarith),min_eq_left (by linarith),mul_one]

lemma rootLarge {ξ : ℕ → ℝ} (hr : run D k v η ξ) (hk : 1 ≤ D.κ) (he : 0 ≤ η)
    (hw : w ∈ Ioo k v) (hh : 1+η ≤ D.b w) (hh' : D.b w < D.κ) :
    D.b w ≤ ξ (w-1) := by
  have hk' := zero_lt_one.trans_le hk
  have hp : 0 < D.b w := by linarith
  have hz := hr.2.1 _ (Ioo_subset_Ico_self hw)
  have hs : 1 ≤ slope D.κ η (D.b w) := by
    rw [saturatedAt hh]
    linarith [div_le_div_of_nonneg_right (show 1 ≤ D.b w by linarith) hk'.le]
  let f := fun t => t-D.b w*slope D.κ η t
  have h0 : f (D.b w) ≤ 0 := sub_nonpos.mpr (le_mul_of_one_le_right hp.le hs)
  obtain ⟨hc,_,ht⟩ := scalarLimits hk he hh'
  obtain ⟨u,hu,hz'⟩ := ((Filter.eventually_ge_atTop (D.b w)).and
    (ht.eventually (Filter.eventually_ge_atTop (ξ w)))).exists
  obtain ⟨z,hz₀,hz₁⟩ := intermediate_value_Icc hu hc.continuousOn
    (show ξ w ∈ Set.Icc (f (D.b w)) (f u) from ⟨h0.trans hz.le,hz'⟩)
  exact hz₀.1.trans ((hr.2.2 w hw).2 z (hp.trans_le hz₀.1) hz₁)

lemma telescope (f : ℕ → ℝ) (h : u ≤ w) :
    ∑ i ∈ Ioc u w, (f (i-1)-f i) = f u-f w := by
  induction w, h using Nat.le_induction with
  | base => simp
  | succ a h ih =>
    rw [sum_Ioc_succ_top h,ih,Nat.add_sub_cancel]
    ring

lemma logQuadratic (x : ℝ) (h : |x| ≤ 1/2) : -log (1-x) ≤ x+x^2 := by
  let f := fun t : ℝ => t+t^2+log (1-t)
  have hd (t : ℝ) (ht : t ≤ 1/2) :
      HasDerivAt f (t*(1-2*t)/(1-t)) t := by
    have hh : 0 < 1-t := by linarith
    have h₁ := ((hasDerivAt_id' t).add ((hasDerivAt_id' t).pow 2)).add
      (((hasDerivAt_id' t).const_sub 1).log hh.ne')
    norm_num at h₁
    convert! h₁ using 1
    field_simp
    ring
  have hf : f 0 = 0 := by simp [f]
  have h₀ : f 0 ≤ f x := by
    rcases le_total 0 x with h₁|h₁
    · have hm : MonotoneOn f (Set.Icc 0 (1/2)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t ht => (hd t ht.2).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (interior_subset ht).2).differentiableAt.differentiableWithinAt)
        intro t ht
        obtain ⟨ht₁,ht₂⟩ := interior_subset ht
        rw [(hd t ht₂).deriv]
        exact div_nonneg (mul_nonneg ht₁ (by linarith)) (by linarith)
      exact hm ⟨le_rfl,by norm_num⟩ ⟨h₁,(abs_le.mp h).2⟩ h₁
    have hm : AntitoneOn f (Set.Iic 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Iic (0:ℝ))
        (fun t ht => (hd t (le_trans (show t ≤ 0 from ht) (by norm_num))).continuousAt.continuousWithinAt)
        (fun t ht => (hd t (le_trans (show t ≤ 0 from Set.mem_Iic.mp (interior_subset ht)) (by norm_num))).differentiableAt.differentiableWithinAt)
      intro t ht
      have ht' : t ≤ 0 := Set.mem_Iic.mp (interior_subset ht)
      rw [(hd t (by linarith)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht' (by linarith)) (by linarith)
    exact hm (show x ∈ Set.Iic 0 from h₁) (Set.mem_Iic.mpr le_rfl) h₁
  rw [hf] at h₀
  dsimp [f] at h₀
  linarith
end Back

end
end Manuscript
