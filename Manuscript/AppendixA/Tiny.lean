-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.ShortMu

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

variable {D : Data} {B M y C : ℝ}

lemma expDom (hc : 0 < C) (hy : 1000000 ≤ y) (hc' : 2*log (C^2) ≤ y) :
    C^2*y^232 ≤ X y := by
  have hp : 0 < y := by linarith
  have hr := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/2)
  rw [← sqrt_eq_rpow] at hr
  have ht : 1000 ≤ sqrt y := le_sqrt_of_sq_le (by linarith)
  apply (log_le_iff_le_exp (by positivity)).mp
  rw [log_mul (by positivity) (by positivity),log_pow y 232]
  push_cast
  nlinarith [sq_sqrt hp.le]

lemma tiny (hc : 0 < C) : uniform fun D y =>
    1 ≤ Λ D y ∧ C*sqrt (Y D y)*Λ D y^14 ≤ X y := by
  intro B _
  refine ⟨max 1000000 (2*log (C^2)),by simp,16,by norm_num,?_⟩
  intro D hd y hy hh
  obtain ⟨hy,hc'⟩ := max_le_iff.mp hy
  obtain ⟨hl,hw,_⟩ := sizeLambda hd.2.2.1 hd.2.1 hd.2.2.2.2.1.2.1 (by linarith) hh
  have hx : 0 < X y := exp_pos _
  have hp : 0 < Λ D y := by linarith
  refine ⟨by linarith,le_of_sq_le_sq ?_ hx.le⟩
  have he : C^2*Λ D y^29 ≤ X y := by
    apply le_trans _ (expDom hc hy hc')
    rw [show y^232 = (y^8)^29 by rw [← pow_mul]]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (min_le_left _ _) _) (sq_nonneg _)
  rw [mul_pow,mul_pow,sq_sqrt hw.le,Y]
  linarith only [mul_le_mul_of_nonneg_right he hx.le]

end Arc

end
end Manuscript
