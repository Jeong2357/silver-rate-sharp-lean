-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.HubBack

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {n : ℕ} {h : Fin n → ℝ}

lemma sizeFloor (hn : 1 ≤ n) (hh : R 1 h false ≤ 1/16) :
    R 1 h false ≠ ⊤ ∧ 0 < (R 1 h false).toReal ∧ (R 1 h false).toReal ≤ 1/16 ∧
    1 ≤ S h ∧ 1/(R 1 h false).toReal ≤ 16*S h := by
  have ht : (1/16 : ENNReal) ≠ ⊤ := by norm_num
  have hf := ne_top_of_le_ne_top ht hh
  have hr : (R 1 h false).toReal ≤ 1/16 := by simpa using ENNReal.toReal_mono ht hh
  have hs := sumPositive h
  have hb := (ENNReal.ofReal_le_iff_le_toReal hf).mp (sumFloor n hn h)
  have hp := lt_of_lt_of_le (by positivity) hb
  refine ⟨hf,hp,hr,?_,?_⟩
  · have he := (div_le_iff₀ (by positivity)).mp (hb.trans hr)
    linarith
  rw [div_le_iff₀ hp]
  linarith [(div_le_iff₀ (by positivity)).mp hb]

theorem maxFloor : anytimeMax := by
  refine ⟨4,by norm_num,?_⟩
  intro n h hm _ hr
  obtain ⟨hf,hp,_,hs,_⟩ := sizeFloor (Nat.succ_pos _) hr
  have hh := (ENNReal.ofReal_le_iff_le_toReal hf).mp (hubWitness h hm)
  have hx : 0 < S h := by linarith
  rw [div_le_iff₀ (by positivity)] at hh
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hp.le]
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (by linarith : 1+S h ≤ 2*S h) 2) hp.le]

end
end Manuscript
