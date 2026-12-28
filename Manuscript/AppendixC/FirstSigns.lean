-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.DirectionsProof

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def part (a : Five) (D : Data) (y : ℝ) (i : ℕ) (z : Row) :=
  z = a.g D y i ∨ z = a.z D y i

lemma coeff {z : Row} (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j)
    (hz : part a D y i z) (v : Fin 5) :
    ∃ t ≥ (0:ℝ), z v = t*a.G D (a.phase i) v := by
  rcases hz with rfl|rfl
  · exact ⟨_,(bounds h.1 hi v).2.1,rfl⟩
  exact ⟨_,(bounds h.1 hi v).1,zEq (mem_Ico.mp hi).2 D y v⟩

lemma common {z : Row} {v w : Fin 5} (h : a.valid D y A)
    (hz : part a D y i z) (ht : ∀ l > i, l ∈ subsets a.u v ↔ l ∈ subsets a.u w) :
    z v = z w := by
  obtain ⟨_,_,_,hb,hc,hj,_⟩ := h.1.1
  have hf (l : ℕ) (hl : i < l) : a.factor D v l = a.factor D w l := by
    rw [Five.factor,Five.factor,eqNext (a:=a) (v:=v) (w:=w)
      (fun m hm => ht m (hl.trans hm)),if_congr (ht l hl) rfl rfl]
  have he : a.G D (a.phase i) v = a.G D (a.phase i) w := by
    unfold Five.phase
    split
    · change a.factor D v a.u.a*(a.factor D v a.u.b*a.factor D v a.u.c) =
        a.factor D w a.u.a*(a.factor D w a.u.b*a.factor D w a.u.c)
      rw [hf _ (by omega),hf _ (by omega),hf _ (by omega)]
    split
    · change a.factor D v a.u.b*a.factor D v a.u.c = a.factor D w a.u.b*a.factor D w a.u.c
      rw [hf _ (by omega),hf _ (by omega)]
    split
    · exact hf _ (by omega)
    rfl
  have hn := eqNext ht
  rcases hz with rfl|rfl
  · simp only [Five.g,hn,he]
  simp only [Five.z,Pi.sub_apply,Five.x,Five.g,hn,he]

def signed (z : Row) := ∑ v, signs v*beta v*z v
lemma lateZero {z : Row} (h : a.valid D y A) (hi : a.u.b ≤ i)
    (hz : part a D y i z) : signed z = 0 := by
  have hu := h.1.1.2.2.2.1
  apply signCancellation <;> apply common h hz <;> intro l hl <;>
    simp [subsets,show l ≠ a.u.a by omega,show l ≠ a.u.b by omega]

lemma signG (h : fine D y A a) (v : Fin 5) : 0 < signs v * a.G D 0 v := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h.1.1.1.1
  have hk := ((ha.trans hb).trans hc).trans hj
  have hx := xiPos h.1.1 v le_rfl hk
  have he := initialSign (le_trans (by norm_num : (32:ℝ) ≤ 1000^50) h.1.2.2.1) h.1.1 v
  rw [Five.init,Five.x,if_neg hk.ne,Five.phase,if_pos ha,mul_left_comm] at he
  exact pos_of_mul_pos_right he hx.le

lemma firstSign {z : Row} (h : fine D y A a) (hi : i ∈ Ico a.u.k a.u.j)
    (hz : part a D y i z) : 0 ≤ signed z := by
  rcases lt_or_ge i a.u.a with he|he
  · apply sum_nonneg
    intro v _
    obtain ⟨t,ht,hv⟩ := coeff h hi hz v
    rw [hv,Five.phase,if_pos he]
    linarith only [mul_nonneg (mul_pos (signG h v) (betaPos v)).le ht]
  rcases lt_or_ge i a.u.b with hu|hu
  · have h₁ : z 1 = z 2 := common h.1.1 hz (fun l hl => by simp [subsets,show l ≠ a.u.a by omega])
    have h₂ : z 3 = z 4 := common h.1.1 hz (fun l hl => by simp [subsets,show l ≠ a.u.a by omega])
    unfold signed
    rw [signMiddle _ h₁ h₂]
    obtain ⟨t,ht,hv⟩ := coeff h hi hz 0
    obtain ⟨s,hs,hw⟩ := coeff h hi hz 1
    rw [hv,gZero,mul_one,hw,Five.phase,if_neg he.not_gt,if_pos hu]
    have ht' : |a.G D 1 1 - -rho| ≤ 1/1000 := closeG h 1 1
    exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hs
      (by linarith [abs_le.mp ht',rho_gt_two])).trans ht)
  exact le_of_eq (lateZero h.1.1 hu hz).symm

end SeqFive

end
end Manuscript
