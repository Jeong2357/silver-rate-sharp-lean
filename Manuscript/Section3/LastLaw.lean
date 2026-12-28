-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.AnyMax

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {n : ℕ} {h : Fin n → ℝ}

def lastLaw (n : ℕ) (i : Time n) : ℝ := if i = Fin.last n then 1 else 0

lemma lastValid (n : ℕ) : law (lastLaw n) :=
  ⟨fun _ => by unfold lastLaw; split <;> norm_num, by simp [lastLaw]⟩

lemma lastMean (f : Time n → ℝ) : expectation (lastLaw n) f = f (Fin.last n) := by
  simp [expectation,lastLaw,ite_mul]

lemma lastPrefix (h : Fin n → ℝ) (f : ℝ → ℝ) :
    prefixSum h (lastLaw n) f = ∑ i, f (h i) := by
  rw [prefixSum,lastMean,Fin.val_last,List.take_of_length_le (by simp),List.map_ofFn,Fin.sum_ofFn];rfl

lemma randomLast (hn : 1 ≤ n) (hr : R 1 h false ≤ 1/16) :
    random (1/(R 1 h false).toReal) 1 h (lastLaw n) := by
  obtain ⟨hf,hp,hh,_⟩ := sizeFloor hn hr
  have hk : 1 ≤ 1/(R 1 h false).toReal := (le_div_iff₀ hp).mpr (by linarith)
  have hg := fromRatio hk hp.le (ENNReal.ofReal_toReal hf).symm.le
  rw [one_div_mul_cancel hp.ne'] at hg
  refine ⟨lastValid _,?_⟩
  intro u
  obtain ⟨i,hi,hi'⟩ := hg u
  rw [hi rfl] at hi'
  rw [lastMean]
  exact hi'

lemma timeCost {c : ℝ} (hc : 0 < c) (hn : 1 ≤ n) (hr : R 1 h false ≤ 1/16)
    (hh : ENNReal.ofReal (c*(n:ℝ)^(-p)) ≤ R 1 h false) :
    (1/(R 1 h false).toReal)^r ≤ c^(-r)*n := by
  obtain ⟨hf,hp,_,_⟩ := sizeFloor hn hr
  have hv := (ENNReal.ofReal_le_iff_le_toReal hf).mp hh
  have hn₀ : (0:ℝ) < n := by exact_mod_cast hn
  apply (rpow_le_rpow (by positivity) (one_div_le_one_div_of_le (by positivity) hv) r_pos.le).trans
  rw [one_div,inv_rpow (by positivity),mul_rpow hc.le (by positivity),← rpow_mul hn₀.le,
    neg_mul,pr,rpow_neg_one,mul_inv,inv_inv,rpow_neg hc.le]

end
end Manuscript
