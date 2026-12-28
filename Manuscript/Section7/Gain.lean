-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.NormLogs

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

theorem fiveGain : FiveGain := by
  intro A ha
  have hk : 0 < K A := by unfold K; positivity
  refine ⟨K A+4+90^3/2,by positivity,?_⟩
  intro B hb
  obtain ⟨s,hs,M,hm,h⟩ := finer ha B hb
  refine ⟨s,hs,M,hm,?_⟩
  intro D hd t ht y hy a hv
  have hf := h D hd t ht y hy a hv
  have hy' : 1 ≤ y := le_trans (by norm_num) hf.1.2.2.1
  have hl := (scaleCentral D t ht (by linarith only [hd.2.1,hd.2.2.1]) y ⟨hy',hy.2⟩).2
  have he : y^(-8:ℤ) ≤ y^((-6:ℝ)/5) := by
    rw [← rpow_intCast]
    exact rpow_le_rpow_of_exponent_le hy' (by norm_num)
  have hc : (90*d y)^3 = 90^3*y^((-6:ℝ)/5) := by
    rw [mul_pow,d,← Real.rpow_mul_natCast (by linarith : 0 ≤ y)]
    norm_num
  have hp := fluctuation hf hl
  have hq := normLogs hd ht hy.2 hf hl
  dsimp only at hp hq ⊢
  rw [hc] at hp
  linarith only [hp,hq,mul_le_mul_of_nonneg_left he (show 0 ≤ K A+4 by positivity)]

end SeqFive

end
end Manuscript
