-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Choose

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

theorem normalization : NormalizationClaim := by
  intro hbad
  obtain ⟨C,hC,hQ⟩ := Kernel.quadraticAverage
  have hr := sub_pos.mpr r_lt_one
  refine ⟨4*C/(1-r),by positivity,?_⟩
  intro M hM
  let m := (M+4)^2
  have hm : M < m := by unfold m; nlinarith
  have hm' := hM.trans_lt hm
  have hp := zero_lt_one.trans hm'
  have hmp := rpow_pos_of_pos hp r
  unfold CountBound at hbad
  push Not at hbad
  obtain ⟨κ,hk,n,hn,h,w,hw,A,hA,hAk,hfail⟩ := hbad (m*m^r) (mul_pos hp hmp)
  have hk' := zero_lt_one.trans_le hk
  have hn' := (rpow_pos_of_pos hk' r).trans_le hn
  obtain ⟨H,⟨hH,hHK⟩,hmax⟩ := maxWeight (div_pos hk' hp) hw.1 h
  have hlarge : m*n ≤ W h w H := by
    apply le_trans _ (hmax (A/m) ⟨div_pos hA hp,div_le_div_of_nonneg_right hAk hp.le⟩)
    have hle := Nanti hw.1 h (div_le_self hA.le hm'.le)
    rw [W,div_rpow hA.le hp.le,div_mul_eq_mul_div,le_div_iff₀ hmp]
    rw [rpow_neg hA.le,← div_eq_mul_inv] at hfail
    have h₁ := (div_lt_iff₀ (rpow_pos_of_pos hA r)).mp (hfail.trans_le hle)
    linarith
  have hK := (le_div_iff₀ hp).mp hHK
  have hhk : H < κ := lt_of_lt_of_le (by nlinarith : H < H*m) hK
  have hHpow : m ≤ H^r := by
    have hu := mul_le_mul_of_nonneg_left (Nbound hw.1 h H) (rpow_pos_of_pos hH r).le
    exact le_of_mul_le_mul_right (hlarge.trans hu) hn'
  have hH1 : 1 ≤ H := by
    by_contra! ht
    have := rpow_lt_one hH.le ht r_pos
    linarith
  have hHm := hHpow.trans (show H^r ≤ H by
    simpa using rpow_le_rpow_of_exponent_le hH1 r_lt_one.le)
  have hN : m ≤ N h w H := by
    have h₂ := (rpow_le_rpow hH.le hhk.le r_pos.le).trans hn
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hH r)
    rw [mul_comm _ m]
    exact (mul_le_mul_of_nonneg_left h₂ hp.le).trans hlarge
  have hN' := hp.trans_le hN
  have hcount : ∀ u : ℝ, 0 < u → u ≤ H → N h w u ≤ W h w H*u^(-r) := by
    intro u hu hu'
    rw [rpow_neg hu.le,← div_eq_mul_inv,le_div_iff₀ (rpow_pos_of_pos hu r),mul_comm]
    exact hmax u ⟨hu,hu'.trans hHK⟩
  have hb : (∫ t in 1/κ..1/H, charge h w t/t) ≤ C/(1-r)*N h w H := by
    have htop := (hQ κ hk 1 zero_lt_one le_rfl n h w hw H hH1 hhk.le).1
    apply htop.trans
    apply (mul_le_mul_of_nonneg_left (integratedWeight hH hcount) (div_pos hC hH).le).trans_eq
    unfold W
    rw [rpow_sub hH,rpow_one]
    have := rpow_pos_of_pos hH r
    field_simp
  obtain ⟨k,⟨hkl,hku⟩,hne,hpaid⟩ := chooseCurvature hH hhk
    (mul_pos (div_pos hC hr) hN') hw.1 hb
  have hkH : (M+4)*H ≤ k := by
    have h₂ := sqrt_nonneg (κ*H)
    have h₃ := sq_sqrt (mul_pos hk' hH).le
    have h₄ := mul_le_mul_of_nonneg_right hK hH.le
    apply le_trans _ hkl
    apply le_of_sq_le_sq _ h₂
    unfold m at h₄
    linarith
  have hHk : H < k := by nlinarith
  have hk1 := hH1.trans_lt hHk
  refine ⟨⟨n,h,w,k,H⟩,?_,(le_div_iff₀ hn').mpr
    ((mul_le_mul_of_nonneg_right hm.le hn'.le).trans hlarge)⟩
  refine ⟨hk1,hH,by dsimp; nlinarith,hm'.le.trans hN,⟨hm.le.trans hHm,
    (le_div_iff₀ hH).mpr (by dsimp; nlinarith),hm.le.trans hN⟩,
    decreaseK (zero_lt_one.trans hk1) hku hw,hne,hcount,?_⟩
  dsimp only
  rw [show 4*C/(1-r)*N h w H=4*(C/(1-r)*N h w H) by ring]
  exact logReplacement κ k H hH hHk hku _ _ (by positivity) hpaid

end
end Manuscript
