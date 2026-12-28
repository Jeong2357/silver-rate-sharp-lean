-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Runs

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Runs
variable {D : Data} {y : ℝ} {l i j v : ℕ}

lemma massBound (hv : v ∈ Icc 1 D.n) (hr : regular D v) :
    sumPos D (before D v) (afterCut D v) ≤ 9*D.b v := by
  have hh := (abs_le.mp (regularIntervals D v hv hr).2.2.2).2
  have he := rpow_le_one_of_one_le_of_nonpos hr.2.1.le (by norm_num : (-2:ℝ)/5 ≤ 0)
  have ht : rho < 3 := by nlinarith [rho_sq,rho_gt_two]
  rw [rho_sq] at hh
  linarith [mul_le_mul_of_nonneg_right he hr.1.le,mul_lt_mul_of_pos_right ht hr.1]

def run (D : Data) (y : ℝ) (l i j : ℕ) :=
  (free D y l i).filter fun a => prev (stops D y i) a = j

lemma earliest {J : Finset ℕ} (hn : J.Nonempty) (f : ℕ → ℝ) :
    ∃ v ∈ J, (∀ u ∈ J, f u ≤ f v) ∧ ∀ u ∈ J, u < v → f u < f v := by
  obtain ⟨w,hw,hmax⟩ := exists_max_image J f hn
  let R := J.filter (fun v => f v = f w)
  have hr : R.Nonempty := ⟨w,mem_filter.mpr ⟨hw,rfl⟩⟩
  obtain ⟨hv,he⟩ := mem_filter.mp (R.min'_mem hr)
  refine ⟨R.min' hr,hv,fun u hu => (hmax u hu).trans_eq he.symm,?_⟩
  intro u hu h
  rw [he]
  exact lt_of_le_of_ne (hmax u hu) (fun e => h.not_ge (min'_le R _ (mem_filter.mpr ⟨hu,e⟩)))

lemma contained (hl : l ≤ 2) (hv : v ∈ run D y l i j)
    (hm : ∀ u ∈ run D y l i j, D.b u ≤ D.b v)
    (ht : ∀ u ∈ run D y l i j, u < v → D.b u < D.b v) :
    run D y l i j ⊆ Ioo (before D v) (afterCut D v) := by
  obtain ⟨hv,hp⟩ := mem_filter.mp hv
  obtain ⟨hn,hx,_⟩ := info (mem_sdiff.mp hv).1
  obtain ⟨hv₁,hv₂⟩ := mem_Icc.mp hn
  intro a ha
  obtain ⟨ha,hq⟩ := mem_filter.mp ha
  obtain ⟨ha₁,ha₂⟩ := mem_Icc.mp (info (mem_sdiff.mp ha).1).1
  have h₁ := before_lt (D:=D) hv₁
  have h₂ := after_gt (D:=D) hv₂
  apply mem_Ioo.mpr
  constructor
  · apply lt_of_le_of_lt _ (show a-1 < a by omega)
    unfold before prev
    apply Finset.sup_le
    intro u hu
    obtain ⟨hu,huv⟩ := mem_filter.mp hu
    have hh := (mem_filter.mp hu).2
    apply Nat.le_sub_one_of_lt
    by_contra! hau
    obtain ⟨hf,he⟩ := between hl ha hv (hq.trans hp.symm) u
      (mem_Icc.mpr ⟨hau,huv.le⟩) (hx.trans_le hh)
    exact hh.not_gt (ht u (mem_filter.mpr ⟨hf,he.trans hq⟩) huv)
  · by_contra! h
    have hh := next_val (h.trans ha₂)
    obtain ⟨hf,he⟩ := between hl hv ha (hp.trans hq.symm) _
      (mem_Icc.mpr ⟨h₂.le,h⟩) (hx.trans hh)
    exact hh.not_ge (hm _ (mem_filter.mpr ⟨hf,he.trans hp⟩))

lemma runBound (D : Data) (y : ℝ) {l : ℕ} (hl : l ≤ 2) (i j : ℕ) :
    (run D y l i j).card ≤ 64 := by
  rcases (run D y l i j).eq_empty_or_nonempty with he|he
  · simp [he]
  obtain ⟨v,hv,hm,ht⟩ := earliest he D.b
  have hs := contained hl hv hm ht
  have h₁ := (mem_filter.mp hv).1
  have h₂ := properties hl h₁
  have hk := massBound (info (mem_sdiff.mp h₁).1).1 h₂.2.2
  have hb : ((run D y l i j).card:ℝ)*(X y/rho^2) ≤ 9*X y := by
    calc
      _ = ∑ _u ∈ run D y l i j, X y/rho^2 := by simp
      _ ≤ ∑ u ∈ run D y l i j, max (D.b u) 0 := by
        apply sum_le_sum
        intro u hu
        have hx := (info (mem_sdiff.mp (mem_filter.mp hu).1).1).2.1
        exact ((threshold hl y).trans hx.le).trans (le_max_left _ _)
      _ ≤ sumPos D (before D v) (afterCut D v) :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => le_max_right _ _)
      _ ≤ _ := hk.trans (by linarith [h₂.2.1])
  rw [← mul_div_assoc,div_le_iff₀ (pow_pos Sharp.pos 2),mul_right_comm (9:ℝ)] at hb
  have hp : 0 < X y := exp_pos _
  have hc := le_of_mul_le_mul_right hb hp
  have hh : ((run D y l i j).card:ℝ) ≤ 64 := by nlinarith [rho_sq]
  exact_mod_cast hh

lemma freeCount (D : Data) (y : ℝ) {l : ℕ} (hl : l ≤ 2) (i : ℕ) :
    (free D y l i).card ≤ (1+(stops D y i).card)*64 := by
  let S := stops D y i
  have hh : Set.MapsTo (prev S) (free D y l i) (insert 0 S : Finset ℕ) := by
    intro a _
    by_cases hn : (S.filter (· < a)).Nonempty
    · obtain ⟨u,hu,he⟩ := exists_mem_eq_sup _ hn id
      exact mem_insert.mpr (Or.inr (show prev S a ∈ S by
        rw [prev,he]; exact (mem_filter.mp hu).1))
    simp [prev,not_nonempty_iff_eq_empty.mp hn]
  rw [card_eq_sum_card_fiberwise hh]
  calc
    _ ≤ ∑ _j ∈ insert 0 S, 64 := sum_le_sum fun j _ => runBound D y hl i j
    _ = (insert 0 S).card*64 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [add_comm];exact card_insert_le _ _)
end Runs

end
end Manuscript
