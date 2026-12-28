-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.ShiftF

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

variable {K L q : ℝ}
lemma lowerThree (hd : D.std B M) (hr : ready D s t) (hs : 8 ≤ s) (ht : star t D.H)
    (hk : 0 < K) (hl : 0 < L) (hq : 0 < q)
    (h : ∀ y ∈ Set.Icc s t, -(K*X y^r/y)*missed D y-K*D.mass*errorTerm D y ≤ three D y)
    (hi : IntervalIntegrable (three D) volume (s+2) t)
    (hm : (∫ y in s..t, risk D y) ≤ L*s^(-q)*total D s t) :
    -K*(L+95)*s^(-min q (1/200))*total D s t ≤ ∫ y in s+2..t, three D y := by
  have h₁ : s+2 ≤ t := by nlinarith [hr.1]
  have h₂ : s ≤ s+2 := by linarith
  have h₃ : 1 ≤ s := by linarith
  have hh := room ht (by linarith)
  have hw := massPos hd
  obtain ⟨he,he'⟩ := errBound hd hr h₃ h₂ h₁ (by linarith)
  have hm' : (∫ y in s+2..t, risk D y) ≤ L*s^(-q)*total D s t := by
    apply le_trans _ hm
    apply intervalIntegral.integral_mono_interval h₂ h₁ le_rfl _ (riskInt D h₃ (h₂.trans h₁))
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    exact riskPos hd (h₃.trans hy.1.le)
  have hm'' := riskInt D (h₃.trans h₂) h₁
  have hu := intervalIntegral.integral_mono_on h₁
    ((hm''.const_mul (-K)).sub (he.const_mul (K*D.mass))) hi (by
      intro y hy
      rw [risk]
      apply le_trans _ (h y ⟨h₂.trans hy.1,hy.2⟩)
      exact le_of_eq (by ring))
  rw [intervalIntegral.integral_sub (hm''.const_mul _) (he.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hu
  have hq' := rpow_le_rpow_of_exponent_le h₃ (neg_le_neg (min_le_left q ((1:ℝ)/200)))
  have hq'' : slow s ≤ s^(-min q (1/200)) :=
    rpow_le_rpow_of_exponent_le h₃ (by linarith [min_le_right q ((1:ℝ)/200)])
  have ht' := mul_le_mul hq'' (massTotal hd s t) hw.le ((slowPos h₃).le.trans hq'')
  have hp := hw.trans_le (massTotal hd s t)
  linarith only [hu,mul_le_mul_of_nonneg_left hm' hk.le,
    mul_le_mul_of_nonneg_left hq' (mul_pos (mul_pos hk hl) hp).le,
    mul_le_mul_of_nonneg_left ht' hk.le,mul_le_mul_of_nonneg_left he' (mul_pos hk hw).le]

lemma jointEstimate (hd : D.std B M) (hr : ready D s t) (hs : 8 ≤ s) (ht : star t D.H)
    (hc : 0 < C) (hk : 0 < K) (hl : 0 < L) (hq : 0 < q)
    (hf : ∀ y ≥ s, y < log D.H → -C*D.mass*(1/y+errorTerm D y) ≤ F D y)
    (h : ∀ y ∈ Set.Icc s t, -(K*X y^r/y)*missed D y-K*D.mass*errorTerm D y ≤ three D y)
    (hm : (∫ y in s..t, risk D y) ≤ L*s^(-q)*total D s t) :
    -((K*(L+95)+1180*C)*s^(-min q (1/200)))*total D s t ≤ joint D s := by
  obtain ⟨hi,hu⟩ := upperThree hd hr hs ht hc hf
  have hv := lowerThree hd hr hs ht hk hl hq h hi hm
  have hh := room ht (by nlinarith [hr.1])
  have hs' : s < log D.H := by nlinarith [hr.1]
  have hf' := floorStart hd hr hs hs' hc (hf s le_rfl hs')
  have h₁ : 1 ≤ s := by linarith
  have hq' : slow s ≤ s^(-min q (1/200)) :=
    rpow_le_rpow_of_exponent_le h₁ (by linarith [min_le_right q ((1:ℝ)/200)])
  have hw := massPos hd
  have hn := mul_le_mul hq' (massTotal hd s t) hw.le ((slowPos h₁).le.trans hq')
  let U := (K*(L+95)+1175*C)*s^(-min q (1/200))*total D s t
  have hl' : -U ≤ 5/2*(∫ y in s..log D.H, F D y) := by
    unfold U
    linarith only [hu,hv,mul_le_mul_of_nonneg_left hn hc.le]
  have hz : 0 < U := by
    have := hw.trans_le (massTotal hd s t)
    have := zero_lt_one.trans_le h₁
    unfold U
    positivity
  have he : -U ≤ r*(∫ y in s..log D.H, F D y) := by
    linarith only [mul_le_mul_of_nonneg_left hl' r_pos.le,
      mul_le_mul_of_nonneg_right (by linarith [r_lt_one] : r ≤ 5/2) hz.le]
  unfold U at he
  unfold joint
  linarith only [he,hf',mul_le_mul_of_nonneg_left hn hc.le]

end Few

end
end Manuscript
