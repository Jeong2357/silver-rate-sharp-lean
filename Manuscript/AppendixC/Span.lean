-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Edge

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

variable {w u : ℕ} {l : Fin 3}
def span (a : Five) (w u : ℕ) (l : Fin 3) :=
  a.u.k ≤ w ∧ w < u ∧ u < a.u.j ∧ ∀ m ∈ Ico w u, a.phase m = l.castSucc

lemma nextSpan (h : fine D y A a) (hs : span a w u l) (v : Fin 5) :
    a.nextV v w = a.nextV v (u-1) ∧ a.G D (a.phase w) v = a.G D (a.phase (u-1)) v := by
  obtain ⟨hk,hu,hj,hm⟩ := hs
  have hh := hm w (mem_Ico.mpr ⟨le_rfl,hu⟩)
  have he := hm (u-1) (mem_Ico.mpr ⟨by omega,by omega⟩)
  have ht := (stage h.1.1 l he).1
  have hn := (stage h.1.1 l hh).2.2
  have hp : (insert a.u.j (subsets a.u v)).filter (w < ·) =
      (insert a.u.j (subsets a.u v)).filter (u-1 < ·) := by
    ext i
    rw [mem_filter,mem_filter]
    refine and_congr_right fun hi => ?_
    rcases mem_insert.mp hi with rfl|hi
    · omega
    have hs' := hn i (subPiv _ _ hi)
    omega
  rw [Five.nextV,Five.nextV,nxt,nxt,hp,he,hh]
  simp

def posSpan (D : Data) (w u : ℕ) := ∑ v ∈ Ioc w u, max (D.b v) 0
lemma spanSum (D : Data) (hw : w < u) : posSpan D w u = sumPos D w u+max (D.b u) 0 := by
  have hh : Ioc w u = insert u (Ioo w u) := by ext; simp; omega
  rw [posSpan,hh,sum_insert (by simp),add_comm]
  rfl

lemma spanSumNext (D : Data) (hw : w < u) (hu : u < i) :
    sumPos D w i = posSpan D w u+sumPos D u i := by
  have hh : Ioo w i = Ioc w u ∪ Ioo u i := by ext; simp; omega
  unfold sumPos posSpan
  rw [hh,sum_union]
  exact disjoint_left.mpr fun _ hx hy => (mem_Ioo.mp hy).1.not_ge (mem_Ioc.mp hx).2

lemma spanEstimate (h : fine D y A a) (hs : span a w u l) (v : Fin 5) :
    |a.x D y u v-a.x D y w v+posSpan D w u*a.G D l.castSucc v| ≤ 14*e A y*X y := by
  obtain ⟨hn,hg⟩ := nextSpan h hs v
  obtain ⟨hk,hu,hj,hm⟩ := hs
  have hl := hm w (mem_Ico.mpr ⟨le_rfl,hu⟩)
  have h₀ := nearXi h.1 v hk (hu.trans hj)
  have h₁ := gLimit h.1 l.castSucc v
  have h₂ := (eSmall h.1).2.2.2.1
  have h₃ := h.1.2.2.2.1
  have hx : 0 < X y := exp_pos _
  have ha : u-1+1 = u := by omega
  have hy : 32 ≤ y := le_trans (by norm_num) h.1.2.2.1
  rw [Five.x,if_neg hj.ne,Five.x,if_neg (hu.trans hj).ne]
  by_cases hv : u ∈ subsets a.u v
  · have ht := linkCut hy h.1.1 v (i:=u-1) (by rwa [ha])
    rw [ha,← hg,hl] at ht
    have he := nextStep (a:=a) v (i:=u-1) (by omega)
      (by rw [ha];exact mem_insert_of_mem hv)
    rw [ha] at he
    rw [hn,he] at h₀
    have hv' := big hy h.1.1 v hv
    rw [← ht,hl,hn,he,spanSum D hu,max_eq_left (by linarith),show
      (1-D.b u)*a.G D l.castSucc v - a.ξ u w*a.G D l.castSucc v +
        (sumPos D w u+D.b u)*a.G D l.castSucc v =
      (1-(a.ξ u w-sumPos D w u))*a.G D l.castSucc v by ring,abs_mul]
    have h₄ : |1-(a.ξ u w-sumPos D w u)| ≤ 2*e A y*X y := by
      unfold e;rw [abs_le];constructor <;> linarith [abs_le.mp h₀,mul_pos h₃ (by linarith : 0 < δ y*X y)]
    exact (mul_le_mul h₄ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₄)).trans_eq (by ring)
  have ht := link h.1.1 v (i:=u-1) (by omega)
  rw [ha,Five.factor,if_neg hv,one_mul,← hg,hl] at ht
  have he := sameNext (a:=a) v (i:=u-1) (by omega) (by rwa [ha])
  rw [ha] at he
  have hm' := nearXi h.1 v (hk.trans hu.le) hj
  rw [hn,he,spanSumNext D hu (nextMem h.1.1 v hj).1] at h₀
  rw [hn,he,hl,← ht,show
    a.ξ (a.nextV v u) u*a.G D l.castSucc v-a.ξ (a.nextV v u) w*a.G D l.castSucc v+
      posSpan D w u*a.G D l.castSucc v =
    (a.ξ (a.nextV v u) u-a.ξ (a.nextV v u) w+posSpan D w u)*a.G D l.castSucc v by ring,abs_mul]
  have h₄ : |a.ξ (a.nextV v u) u-a.ξ (a.nextV v u) w+posSpan D w u| ≤ 2*e A y*X y := by
    unfold e;rw [abs_le];constructor <;> linarith [abs_le.mp h₀,abs_le.mp hm']
  exact (mul_le_mul h₄ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₄)).trans_eq (by ring)

end SeqFive

end
end Manuscript
