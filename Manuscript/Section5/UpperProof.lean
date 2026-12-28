-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Large

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

theorem upper : JointUpperBound := by
  obtain ⟨c,hc,C,hC,hj⟩ := allJumps
  obtain ⟨A,hA,hp⟩ := payment
  have hp₀ := p_pos
  let ε := p/(8*C*A)
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨s₁,_,hs₁⟩ := smallExponent he (show 0 < 8*r-1 by linarith [r_bounds.1])
  obtain ⟨m,_,hm⟩ := smallExponent he (show 0 < r/4 by linarith [r_pos])
  obtain ⟨s₂,_,hs₂⟩ := ends (p/4) (by positivity)
  refine ⟨min c (p/2),lt_min hc (by positivity),max 8 (max s₁ s₂),
    le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro s hs B hB
  obtain ⟨hs₀,hs',hs''⟩ := show 8 ≤ s ∧ s₁ ≤ s ∧ s₂ ≤ s by simpa using hs
  obtain ⟨M,hM,hM'⟩ := hs₂ s hs'' B hB
  let K := max M (max m (exp s+1))
  have h₁ : M ≤ K := le_max_left _ _
  have h₂ : m ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : exp s+1 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hM.trans h₁,?_⟩
  intro D hd hu t ht
  have hH := hd.2.1
  have hs₃ : exp s < D.H := (lt_add_one _).trans_le (h₃.trans hd.2.2.2.2.1.1)
  have hs₄ := (lt_log_iff_exp_lt hH).mpr hs₃
  have ht₁ := starBelow ht ((exp_le_exp.mpr (by linarith : 1 ≤ s)).trans_lt hs₃)
  obtain ⟨e,he',he''⟩ := hM' D (weakenStd hd h₁) (h₁.trans hu)
  have heq := tendsto_nhds_unique he' (upperLimit (zero_lt_one.trans hd.1) (by linarith : 0 < log D.H))
  rw [heq] at he''
  have h₄ := summed hc hC hd (hj B K D hd) hs₀ hs₄ ht₁
  have h₅ := hp B hB K (zero_lt_one.trans_le (hM.trans h₁)) D hd s (by linarith) hs₄.le
  have h₆ := hs₁ s hs'
  rw [neg_sub] at h₆
  have h₇ := hm _ (h₂.trans hd.2.2.2.2.1.2.1)
  rw [rpow_neg (div_pos (zero_lt_one.trans hd.1) hH).le,← inv_rpow
    (div_pos (zero_lt_one.trans hd.1) hH).le,inv_div] at h₇
  have h₈ : C*weight D s (log D.H) (chargeAt D) ≤ p/4*D.mass := by
    apply (mul_le_mul_of_nonneg_left (h₅.trans
      (mul_le_mul_of_nonneg_left (add_le_add h₆ h₇) (mul_pos hA (massPos hd)).le)) hC.le).trans
    exact le_of_eq (by unfold ε;field_simp;ring)
  have h₉ := weightPos hd s t (deviation D) (fun v => (devBounds D v).1)
  unfold joint at h₄
  rw [total,joint]
  linarith only [h₄,he'',h₈,mul_le_mul_of_nonneg_right (min_le_left c (p/2)) h₉,
    mul_le_mul_of_nonneg_right (min_le_right c (p/2)) (massPos hd).le]

end Upper

end
end Manuscript
