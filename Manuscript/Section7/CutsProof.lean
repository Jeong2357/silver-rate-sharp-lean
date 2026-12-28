-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.SharpProof

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma before_lt {D : Data} {v : ℕ} (hv : 1 ≤ v) : before D v < v := by
  apply lt_of_le_of_lt _ (show v-1 < v by omega)
  unfold before prev
  apply Finset.sup_le
  intro i hi
  have := (mem_filter.mp hi).2
  exact Nat.le_sub_one_of_lt this

lemma after_gt {D : Data} {v : ℕ} (hv : v ≤ D.n) : v < afterCut D v := by
  have h : ((((Icc 1 D.n).filter (fun i => D.b v < D.b i)).filter
      (v < ·)).sup (fun i => D.n+1-i)) ≤ D.n-v := by
    apply Finset.sup_le
    intro i hi
    have := (mem_filter.mp hi).2
    omega
  unfold afterCut nxt
  omega

lemma next_val {D : Data} {v : ℕ} (h : afterCut D v ≤ D.n) :
    D.b v < D.b (afterCut D v) := by
  let T := ((Icc 1 D.n).filter (fun i => D.b v < D.b i)).filter (v < ·)
  have he : afterCut D v = D.n+1-T.sup (fun i => D.n+1-i) := rfl
  have hn : T.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0, sup_empty] at he
    simp at he
    omega
  obtain ⟨i,hi,hi'⟩ := exists_mem_eq_sup T hn (fun i => D.n+1-i)
  obtain ⟨hi₁,hi₂⟩ := mem_filter.mp (mem_filter.mp hi).1
  have hin := (mem_Icc.mp hi₁).2
  rw [he,hi',show D.n+1-(D.n+1-i)=i by omega]
  exact hi₂

lemma posSum (D : Data) (a b : ℕ) : 0 ≤ sumPos D a b :=
  sum_nonneg (fun i _ => le_max_right _ _)

lemma mergePos {D : Data} {v : ℕ} (hv : v ∈ Icc 1 D.n) (h : 0 < D.b v) :
    sumPos D (before D v) (afterCut D v) =
    sumPos D (before D v) v + sumPos D v (afterCut D v) + D.b v := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hv
  have ht := before_lt (D:=D) h₁
  have hu := after_gt (D:=D) h₂
  have he : Ioo (before D v) (afterCut D v) =
      insert v (Ioo (before D v) v ∪ Ioo v (afterCut D v)) := by
    ext i
    simp only [mem_insert,mem_union,mem_Ioo]
    omega
  have hd : Disjoint (Ioo (before D v) v) (Ioo v (afterCut D v)) := by
    simp only [disjoint_left,mem_Ioo]
    omega
  unfold sumPos
  rw [he,sum_insert (by simp), sum_union hd,max_eq_left h.le,add_comm]

lemma devBounds (D : Data) (v : ℕ) : deviation D v ∈ Set.Icc (0:ℝ) 1 := by
  unfold deviation dev
  split
  · exact ⟨le_min zero_le_one (by positivity),min_le_left _ _⟩
  exact ⟨zero_le_one,le_rfl⟩

theorem regularIntervals (D : Data) (v : ℕ) (hv : v ∈ Icc 1 D.n) (reg : regular D v) :
    let e := log (D.b v)^((-2:ℝ)/5)
    afterCut D v ≤ D.n ∧
    |sumPos D (before D v) v-rho*D.b v| ≤ e*D.b v ∧
    |sumPos D v (afterCut D v)-rho*D.b v| ≤ e*D.b v ∧
    |sumPos D (before D v) (afterCut D v)-rho^2*D.b v| ≤ 2*e*D.b v := by
  obtain ⟨hp,hy,_,h⟩ := reg
  have h₀ : 0 < log (D.b v) := by linarith
  let e := log (D.b v)^((-2:ℝ)/5)
  have he : 0 ≤ e := (rpow_pos_of_pos h₀ _).le
  have h₁ : log (D.b v)^((-4:ℝ)/5) < 1 :=
    rpow_lt_one_of_one_lt_of_neg hy (by norm_num)
  have hu : afterCut D v ≤ D.n := by
    by_contra h'
    rw [deviation,if_neg h'] at h
    exact (not_le.mpr h₁) h
  rw [deviation,if_pos hu,dev] at h
  have hh := (min_le_iff.mp h).resolve_left h₁.not_ge
  have he₂ : log (D.b v)^((-4:ℝ)/5) = e^2 := by
    rw [show (-4:ℝ)/5=(-2:ℝ)/5*(↑(2:ℕ)) by norm_num,rpow_mul_natCast h₀.le]
  rw [he₂] at hh
  have bound (a : ℝ) (ha : (a/D.b v-rho)^2 ≤ e^2) :
      |a-rho*D.b v| ≤ e*D.b v := by
    have h' : |a/D.b v-rho| ≤ e := by nlinarith [sq_abs (a/D.b v-rho)]
    rw [← div_le_iff₀ hp,← show |(a-rho*D.b v)/D.b v| = |a-rho*D.b v|/D.b v by rw [abs_div,abs_of_pos hp],sub_div, mul_div_cancel_right₀ _ hp.ne']
    exact h'
  have hl := bound (sumPos D (before D v) v) (by nlinarith [sq_nonneg (sumPos D v (afterCut D v)/D.b v-rho)])
  have hr := bound (sumPos D v (afterCut D v)) (by nlinarith [sq_nonneg (sumPos D (before D v) v/D.b v-rho)])
  refine ⟨hu,hl,hr,?_⟩
  rw [mergePos hv hp,rho_sq,abs_le]
  rw [abs_le] at hl hr
  change -(2*e*D.b v) ≤ _ ∧ _ ≤ 2*e*D.b v
  constructor <;> linarith

end
end Manuscript
