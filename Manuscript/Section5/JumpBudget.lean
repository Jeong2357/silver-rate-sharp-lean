-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.WindowCost

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

def events (D : Data) (σ : ℕ) (s : ℝ) :=
  (right D σ s).filter fun v => D.b v < X (log D.H)

lemma eventMem (hp : 0 < D.H) :
    v ∈ events D σ s ↔ v ∈ Icc 1 σ ∧ 0 < D.b v ∧ log (D.b v) ∈ Set.Ioo s (log D.H) := by
  simp only [events,right,mem_filter,Set.mem_Ioo]
  constructor
  · rintro ⟨⟨hv,hh⟩,he⟩
    have h := (exp_pos _).trans hh
    exact ⟨hv,h,(lt_log_iff_exp_lt h).mpr hh,(log_lt_iff_lt_exp h).mpr he⟩
  rintro ⟨hv,h,h₁,h₂⟩
  exact ⟨⟨hv,(lt_log_iff_exp_lt h).mp h₁⟩,(log_lt_iff_lt_exp h).mp h₂⟩

lemma jumpBudget {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hd : D.std B M)
    (hj : ∀ y ≥ (1:ℝ), y < log D.H → ∀ i ≤ D.n, ∀ v ∈ Icc 1 i, D.b v = X y →
      jump D v i ≤ -c*(D.b v)^r*deviation D v+C*(P D y)^r)
    (hs : 1 ≤ s) (ht : t < log D.H) (hi : σ ≤ D.n) :
    ∑ v ∈ events D σ s, jump D v σ ≤
      -c * (∑ v ∈ window D s t σ, D.b v^r * deviation D v) +
      C * (∑ v ∈ window D s (log D.H) σ, D.b v^r * chargeAt D v) := by
  have hh := hd.2.1
  have hk := zero_lt_one.trans hd.1
  have hl := zero_lt_one.trans_le hs
  have hf (v : ℕ) (hv : v ∈ events D σ s) :
      jump D v σ ≤ -c*(D.b v^r*deviation D v) + C*(D.b v^r*chargeAt D v) := by
    obtain ⟨hv',hp,h₁,h₂⟩ := (eventMem hh).mp hv
    rw [← mul_assoc]
    exact (hj _ (hs.trans h₁.le) h₂ σ hi v hv' (exp_log hp).symm).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (paid hk hp (hl.trans h₁)).2 hC.le))
  apply (sum_le_sum hf).trans
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  apply add_le_add
  · apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hc.le)
    apply sum_le_sum_of_subset_of_nonneg
    · intro v hv
      obtain ⟨hv',hp,h₁,h₂⟩ := mem_filter.mp hv
      exact (eventMem hh).mpr ⟨hv',hp,h₁,h₂.trans_lt ht⟩
    intro v hv _
    exact mul_nonneg (rpow_pos_of_pos ((eventMem hh).mp hv).2.1 _).le (devBounds D v).1
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨hv',hp,h₁,h₂⟩ := (eventMem hh).mp hv
    exact mem_filter.mpr ⟨hv',hp,h₁,h₂.le⟩
  intro v hv _
  obtain ⟨_,hp,h₁,_⟩ := mem_filter.mp hv
  exact mul_nonneg (rpow_pos_of_pos hp _).le (paid hk hp (hl.trans h₁)).1

lemma summed {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (hd : D.std B M)
    (hj : ∀ y ≥ (1:ℝ), y < log D.H → ∀ i ≤ D.n, ∀ v ∈ Icc 1 i, D.b v = X y →
      jump D v i ≤ -c*(D.b v)^r*deviation D v+C*(P D y)^r)
    (hs : 8 ≤ s) (hs' : s < log D.H) (ht : t < log D.H) :
    endpoint D (log D.H)-U D s+joint D s ≤
      -c*weight D s t (deviation D)+C*weight D s (log D.H) (chargeAt D) := by
  have hk := zero_lt_one.trans hd.1
  have h : D.avg (fun i => pot D (left D i (log D.H)) (log D.H) -
        pot D (right D i s) s+r*(∫ y in s..log D.H, moving D i y)) ≤
      -c*weight D s t (deviation D)+C*weight D s (log D.H) (chargeAt D) := by
    rw [weight,weight,← avgMul,← avgMul,← avgSum]
    exact avgMono hd.2.2.2.2.2.1.1 fun i hi =>
      (telescope hk hi hs hs' (rightActive D i s)).2.trans
        (jumpBudget hc hC hd hj (by linarith) ht hi)
  rw [avgSum,avgDiff,avgMul] at h
  have he : D.avg (fun i => pot D (right D i s) s) = U D s-F D s := by
    rw [uEq,fEq,← avgDiff];simp only [potEq,moving]
  rw [he] at h
  rw [joint,(fInt hk hs hs').2,endpoint]
  linarith only [h]

end Upper

end
end Manuscript
