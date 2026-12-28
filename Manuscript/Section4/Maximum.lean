-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Average

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {n : ℕ} {h : Fin n → ℝ} {w : Time n → ℝ}

lemma Nnonneg (hw : law w) (h : Fin n → ℝ) (A : ℝ) : 0 ≤ N h w A :=
  by unfold N expectation; exact sum_nonneg fun i _ => mul_nonneg (hw.1 i) (Nat.cast_nonneg _)

lemma Nbound (hw : law w) (h : Fin n → ℝ) (A : ℝ) : N h w A ≤ n := by
  calc
    _ ≤ ∑ i, w i * n := by
      unfold N expectation
      apply sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (hw.1 i)
      have ht : count h i A ≤ n := by
        apply (List.length_filter_le _ _).trans
        simp
      exact Nat.cast_le.mpr ht
    _ = _ := by rw [← sum_mul,hw.2,one_mul]

lemma Nanti (hw : law w) (h : Fin n → ℝ) : Antitone (N h w) := by
  intro x y hxy
  unfold N expectation
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw.1 i)
  apply Nat.cast_le.mpr
  unfold count
  generalize List.take _ _ = l
  induction l with
  | nil => simp
  | cons b l ih =>
    by_cases hx : x ≤ b
    · by_cases hy : y ≤ b <;> simp [List.filter_cons,hx,hy] <;> omega
    have hy := mt (hxy.trans ·) hx
    simp [List.filter_cons,hx,hy,ih]

lemma maxWeight {K : ℝ} (hK : 0 < K) (hw : law w) (h : Fin n → ℝ) :
    ∃ H ∈ Set.Ioc 0 K, ∀ u ∈ Set.Ioc 0 K, W h w u ≤ W h w H := by
  let S := insert K ((univ.image h).filter fun t => 0 < t ∧ t ≤ K)
  have hmem (u : ℝ) (hu : u ∈ S) : u ∈ Set.Ioc 0 K := by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨hK,le_rfl⟩
    exact (mem_filter.mp hu).2
  obtain ⟨H,hH,hm⟩ := exists_max_image S (W h w) ⟨K,mem_insert_self _ _⟩
  refine ⟨H,hmem _ hH,?_⟩
  intro u hu
  let T := S.filter (u ≤ ·)
  have ht : T.Nonempty := ⟨K,mem_filter.mpr ⟨mem_insert_self _ _,hu.2⟩⟩
  let v := T.min' ht
  obtain ⟨hv,huv⟩ := mem_filter.mp (T.min'_mem ht)
  have hvk : v ≤ K := (hmem v hv).2
  have he : N h w u = N h w v := by
    unfold N expectation
    apply sum_congr rfl
    intro i _
    have hl : ((List.ofFn h).take i.val).filter (fun b => decide (u ≤ b)) =
        ((List.ofFn h).take i.val).filter (fun b => decide (v ≤ b)) := by
      apply List.filter_congr
      intro b hb
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hb)
      have hh : u ≤ b ↔ v ≤ b := by
        refine ⟨fun hb => ?_,huv.trans⟩
        rcases le_total b K with hbk|hbk
        · exact min'_le _ _ (mem_filter.mpr ⟨mem_insert_of_mem
            (mem_filter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,hj⟩,hu.1.trans_le hb,hbk⟩),hb⟩)
        exact hvk.trans hbk
      simp [hh]
    simp only [count,hl]
  apply le_trans _ (hm v hv)
  rw [W,W,he]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow hu.1.le huv r_pos.le) (Nnonneg hw h v)

lemma integratedWeight {A B : ℝ} (ha : 0 < A)
    (hb : ∀ u : ℝ, 0 < u → u ≤ A → N h w u ≤ B*u^(-r)) :
    (∫ u in (0:ℝ)..A, N h w u) ≤ B*(A^(1-r)/(1-r)) := by
  have hr : -1 < -r := by linarith [r_lt_one]
  have he := intervalIntegral.integral_mono_on_of_le_Ioo ha.le (NInt h w _ _)
    ((intervalIntegral.intervalIntegrable_rpow' hr).const_mul B)
    (fun u hu => hb u hu.1 hu.2.le)
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hr),
    show -r+1=1-r by ring,zero_rpow (sub_pos.mpr r_lt_one).ne',sub_zero] at he
  exact he

end
end Manuscript
