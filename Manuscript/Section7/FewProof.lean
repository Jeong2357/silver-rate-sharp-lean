-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.SmallTotal

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma massTotal (hd : D.std B M) (s t : ℝ) : D.mass ≤ total D s t :=
  le_add_of_nonneg_right (weightPos hd s t (deviation D) (fun v => (devBounds D v).1))

theorem few : FewDefects := by
  intro B hB
  obtain ⟨K,hk,s₀,_,m,hm,h⟩ := priceBound hB
  obtain ⟨C,hc,hc'⟩ := unitMass
  let L := 95*K+1400+320*exp 1*C
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L+2*(12*C+4),by positivity,1/200,by norm_num,max 4 s₀,by simp,?_⟩
  intro s hs
  obtain ⟨hs,hs₀⟩ := max_le_iff.mp hs
  have h₁ : 1 ≤ s := by linarith
  obtain ⟨M,hM,hready⟩ := setup B h₁
  refine ⟨max M m,hM.trans (le_max_left ..),?_⟩
  intro D hd t ht
  have hr := hready D (weakenStd hd (le_max_left ..)) t ht
  have hst : s ≤ t := by nlinarith [hr.1]
  have hh := room ht (hs.trans hst)
  have hh' : t < log D.H := by linarith
  have hu (y : ℝ) (hy : y ≤ log D.H) : weight D y (y+1) (fun _ => 1) ≤ C*D.mass := by
    obtain ⟨hu,hv⟩ := hc' B hB _ (lt_of_lt_of_le zero_lt_one (hM.trans (le_max_left ..))) D hd y hy
    exact hu.trans hv
  obtain ⟨hi,hq⟩ := errBound hd hr h₁ le_rfl hst hh'.le
  obtain ⟨hi',hq'⟩ := slowInt h₁ hst
  have h₃ := (exchange D (rareStep D) (fun j => rareInt D j h₁ hst)).1
  have h₄ := (exchange D (closeStep D) (fun j => closeInt D j h₁ hst)).1
  have ht' := intervalIntegral.integral_mono_on hst (riskInt D h₁ hst)
    ((((hi.const_mul (K*D.mass)).add (hi'.const_mul (7*D.mass))).add
      (h₃.const_mul 2)).add (h₄.const_mul 2))
    (fun y hy => h D (weakenStd hd (le_max_right ..)) t ht y ⟨hs₀.trans hy.1,hy.2⟩)
  rw [intervalIntegral.integral_add (((hi.const_mul _).add (hi'.const_mul _)).add (h₃.const_mul _)) (h₄.const_mul _),
    intervalIntegral.integral_add ((hi.const_mul _).add (hi'.const_mul _)) (h₃.const_mul _),
    intervalIntegral.integral_add (hi.const_mul _) (hi'.const_mul _)] at ht'
  simp only [intervalIntegral.integral_const_mul] at ht'
  have hw := massPos hd
  apply ht'.trans
  rw [show (-(1/200):ℝ) = -1/200 by ring]
  change _ ≤ (L+2*(12*C+4))*slow s*total D s t
  have hv := mul_le_mul_of_nonneg_left (massTotal hd s t) (mul_pos hl (slowPos h₁)).le
  unfold L at hv ⊢
  linarith only [hv,mul_le_mul_of_nonneg_left hq (mul_pos hk hw).le,
    mul_le_mul_of_nonneg_left hq' hw.le,rareBound hd hc hu hs hst hh',nearBound hd hc hu hs hst hh]

end Few

end
end Manuscript
