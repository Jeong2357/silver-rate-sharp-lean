-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Pieces

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma logTheta (h : fine D y A a) (v : Fin 5) :
    theta D y a.u v = (log (D.b a.u.j) + ∑ i ∈ subsets a.u v, log (D.b i)) -
      ∑ i ∈ starts a v, log (fromL a D y v i) := by
  have hp := h.1.2.2.2.2.1
  have hx : 0 < X y := exp_pos _
  have h₁ (i : ℕ) (hi : i ∈ ends a v) : 0 < D.b i := by
    rcases mem_insert.mp hi with rfl|hi
    · exact hx.trans (mem_filter.mp h.1.1.1.1.2.1).2
    exact lt_trans (by linarith : 0 < X y/6) (pivotCost h.1 (subPiv _ _ hi)).1
  let f := fun w => log (sumPos D (prev (insert a.u.k (ends a v)) w) w+P D y/6)
  have h₂ : ∑ i ∈ starts a v, log (fromL a D y v i) = ∑ i ∈ ends a v, f i := by
    rw [← forwardSum h.1.1]
    apply sum_congr rfl
    intro i hi
    unfold f fromL
    rw [(maps h.1.1 hi).2]
  have h₃ : (∑ i ∈ ends a v, log (D.b i)) = log (D.b a.u.j)+∑ i ∈ subsets a.u v,log (D.b i) :=
    sum_insert (sizeCuts h.1.1 v).2.1
  rw [← h₃,h₂,← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  apply log_div (h₁ i hi).ne'
  change sumPos D (prev (insert a.u.k (ends a v)) i) i+P D y/6 ≠ 0
  linarith [posSum D (prev (insert a.u.k (ends a v)) i) i]

lemma xProduct (h : fine D y A a) (v : Fin 5) :
    a.init D y v = fromX a v a.u.k * ∏ i ∈ subsets a.u v, a.factor D v i := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h.1.1.1.1
  have hk := ((ha.trans hb).trans hc).trans hj
  rw [Five.init,Five.x,if_neg hk.ne,Five.phase,if_pos ha]
  congr 1
  change a.factor D v a.u.a*(a.factor D v a.u.b*a.factor D v a.u.c) = _
  have hh (i : ℕ) : a.factor D v i = if i ∈ subsets a.u v then a.factor D v i else 1 := by
    split
    · rfl
    rename_i ht
    rw [Five.factor,if_neg ht]
  rw [hh a.u.a,hh a.u.b,hh a.u.c]
  fin_cases v <;> simp [subsets,hb.ne,hc.ne,(hb.trans hc).ne,hb.ne',hc.ne',(hb.trans hc).ne']

lemma logInitial (h : fine D y A a) (v : Fin 5) :
    log |a.init D y v| = (∑ i ∈ starts a v, log (fromX a v i)) -
        ∑ i ∈ subsets a.u v, log (D.b i-1) := by
  have hy : 32 ≤ y := le_trans (by norm_num) h.1.2.2.1
  have hn (i : ℕ) (hi : i ∈ subsets a.u v) := (factorNeg hy h.1.1 v hi).ne
  have hp (i : ℕ) (hi : i ∈ starts a v) : 0 < fromX a v i :=
    xiPos h.1.1 v (mem_Ico.mp (startRange' h.1.1 hi)).1 (mem_Ico.mp (startRange' h.1.1 hi)).2
  rw [log_abs,xProduct h,log_mul (hp _ (mem_insert_self _ _)).ne' (prod_ne_zero_iff.mpr hn),
    log_prod hn,starts,sum_insert (sizeCuts h.1.1 v).1,add_sub_assoc,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [Five.factor,if_pos hi]
  change log (-fromX a v i / (D.b i - 1)) = _
  rw [log_div (neg_ne_zero.mpr (hp _ (mem_insert_of_mem hi)).ne')
    (sub_pos.mpr (big hy h.1.1 v hi)).ne',← log_abs (-fromX a v i),abs_neg,log_abs]

end SeqFive

end
end Manuscript
