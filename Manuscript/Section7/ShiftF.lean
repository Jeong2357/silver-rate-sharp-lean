-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.EdgesF

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma shiftF (hd : D.std B M) (hr : ready D s t) (hs : 8 ≤ s) (ht : star t D.H)
    (hc : 0 < C) (hf : ∀ y ≥ s, y < log D.H → -C*D.mass*(1/y+errorTerm D y) ≤ F D y)
    (hx : 0 ≤ x) (hx' : x ≤ 2) :
    IntervalIntegrable (fun y => F D (y-x)) volume (s+2) t ∧
    (∫ y in s+2..t, F D (y-x)) ≤
      (∫ y in s..log D.H, F D y)+470*C*D.mass*slow s := by
  have h₁ : s+2 ≤ t := by nlinarith [hr.1]
  have h₂ := room ht (by linarith)
  have ha : s ≤ s+2-x := by linarith
  have hb : s+2-x ≤ t-x := by linarith
  have hh : t-x ≤ log D.H := by linarith
  have he := onInterval hd (hs.trans ha) hb
  constructor
  · simpa using he.comp_sub_right x
  rw [intervalIntegral.integral_comp_sub_right]
  have hu := floorEdge hd hr hs hc hf le_rfl ha (hb.trans hh) (by
    have hp := reciprocal (by linarith : 1 ≤ s)
    linarith [slowPos (by linarith : 1 ≤ s),mul_nonneg hx (show 0 ≤ 1/s by
      exact one_div_nonneg.mpr (by linarith))])
  have hv := floorEdge hd hr hs hc hf (ha.trans hb) hh le_rfl (endLength hr hs ht (by linarith))
  rw [← intervalIntegral.integral_add_adjacent_intervals (onInterval hd hs (ha.trans hb))
    (onInterval hd (hs.trans (ha.trans hb)) hh),
    ← intervalIntegral.integral_add_adjacent_intervals (onInterval hd hs ha) he]
  linarith

lemma upperThree (hd : D.std B M) (hr : ready D s t) (hs : 8 ≤ s) (ht : star t D.H)
    (hc : 0 < C) (hf : ∀ y ≥ s, y < log D.H → -C*D.mass*(1/y+errorTerm D y) ≤ F D y) :
    IntervalIntegrable (three D) volume (s+2) t ∧
    (∫ y in s+2..t, three D y) ≤
      (5/2)*(∫ y in s..log D.H, F D y)+1175*C*D.mass*slow s := by
  obtain ⟨hp,hq⟩ := Level.rhoSize
  obtain ⟨hi,hu⟩ := shiftF hd hr hs ht hc hf le_rfl (by norm_num)
  simp only [sub_zero] at hi hu
  obtain ⟨hi',hv⟩ := shiftF hd hr hs ht hc hf hp.le (by linarith)
  obtain ⟨hi'',hw⟩ := shiftF hd hr hs ht hc hf (show 0 ≤ 2*log rho by linarith) (by linarith)
  refine ⟨((hi.div_const 6).add hi').add (hi''.const_mul _),?_⟩
  unfold three
  rw [intervalIntegral.integral_add ((hi.div_const _).add hi') (hi''.const_mul _),
    intervalIntegral.integral_add (hi.div_const _) hi',intervalIntegral.integral_div,
    intervalIntegral.integral_const_mul]
  linarith only [hu,hv,hw]

end Few

end
end Manuscript
