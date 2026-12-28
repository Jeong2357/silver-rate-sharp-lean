-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Missed

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

def family (D : Data) (y : ℝ) (i : ℕ) :=
  ((longSet D y).filter (· ≤ i)).image (fun j => (prev (cuts D y) j,j))

lemma families (D : Data) (y : ℝ) (i : ℕ) {u : ℕ × ℕ} (hu : u ∈ family D y i) :
    u.1 = prev (cuts D y) u.2 ∧ u.2 ∈ cuts D y ∧
    u.1 < u.2 ∧ u.2 ≤ i ∧ long D y (Ioc u.1 u.2) := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
  obtain ⟨hj,hi⟩ := mem_filter.mp hj
  obtain ⟨hj,h⟩ := mem_filter.mp hj
  exact ⟨rfl,hj,prevLt (cuts D y) (mem_Icc.mp (mem_filter.mp hj).1).1,hi,h⟩

lemma longCount (hB : 0 < B) : ∃ K > 0, centralAt B fun D y =>
    ecount D (longSet D y) ≤ K*D.mass*(X y)^(-r)*errorTerm D y := by
  obtain ⟨C,hc,h⟩ := exceptional B hB
  obtain ⟨s,_,m,hm,h₁⟩ := centralFromUniform h
  refine ⟨2*C,by positivity,max 2 s,by simp,_,hm,?_⟩
  intro D hd t ht y hy
  have hy' := max_le_iff.mp hy.1
  have he := h₁ D hd t ht y ⟨hy'.2,hy.2⟩ (family D y)
    (fun i _ _ hu => (families D y i hu).2.2) (by
      intro i _ a ha b hb hn
      obtain ⟨ha',ha'',_⟩ := families D y i ha
      obtain ⟨hb',hb'',_⟩ := families D y i hb
      rw [ha',hb']
      apply disjoint_left.mpr
      intro v hv hv'
      have hh := Level.separate ha'' hb'' hv hv'
      exact hn (Prod.ext (ha'.trans (by rw [hh,hb'])) hh))
  have hl : 2 ≤ Λ D y := by
    rw [(scaleCentral D t ht (by linarith [hd.2.2.1,hd.2.1]) y ⟨by linarith [hy'.1],hy.2⟩).2]
    exact le_trans (by norm_num : (2:ℝ) ≤ 2^8) (pow_le_pow_left₀ (by norm_num) hy'.1 _)
  have hw : 0 < Y D y := mul_pos (exp_pos _) (by linarith)
  apply le_trans _ ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))
  rw [← avgMul]
  apply avgMono hd.2.2.2.2.2.1.1
  intro i _
  simp only [family,card_image_of_injOn (show Set.InjOn
    (fun j => (prev (cuts D y) j,j)) _ from fun _ _ _ _ e => congrArg Prod.snd e)]
  linarith only [muNonneg hw (Ioc 0 i),mul_le_mul_of_nonneg_left (Chain.logHalf hl)
    (Nat.cast_nonneg (α:=ℝ) (((longSet D y).filter (· ≤ i)).card))]

end Few

end
end Manuscript
