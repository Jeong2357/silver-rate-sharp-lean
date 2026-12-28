-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixB.JoinSize

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Join
variable {D : Data} {k j i : ℕ} {y ζ s t : ℝ}
variable {a b : Line}

lemma endDot {x w U : ℝ} (t : ℝ) (hz : 0 < ζ) (hx : |x| ≤ U) (hw : |w| ≤ U) :
    |⟪vec x (t*w),vec (-ζ) (t*ζ)⟫_ℝ| ≤ (1+t^2)*U*ζ := by
  rw [dot,mul_mul_mul_comm t w t ζ,← sq]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos hz,abs_of_nonneg (sq_nonneg t)]
  linarith only [mul_le_mul_of_nonneg_right hx hz.le,
    mul_le_mul_of_nonneg_right hw (mul_nonneg (sq_nonneg t) hz.le)]

lemma checkFits {A : ℝ} (ha : valid a D y k j (-ζ) s) (hb : valid b D y k j ζ s)
    (t : ℝ) (hz : 0 < ζ) (hw : 1 ≤ Y D y) (hA : 1 ≤ A)
    (hm : 5*exp (mu D y (Ioc k j))*ζ*A ≤ height D y k j)
    (l : ℕ) (b' : Block) (ho : b'.ok D j l) (habs : b'.absolute D y A j l) :
    fits k j l (join a b t) b' := by
  intro i hi u hu
  have hy := zero_lt_one.trans_le hw
  have hE := one_le_exp_iff.mpr (muNonneg hy (Ioc k j))
  obtain ⟨hz₁,hg₁⟩ := sizeLine ha hw hi
  obtain ⟨hz₂,hg₂⟩ := sizeLine hb hw hi
  obtain ⟨hc,hd⟩ := le_min_iff.mp (charges ha hb t hi)
  obtain ⟨_,hq,hq',_⟩ := ho.2.2.2.2 _ hu
  obtain ⟨hu₁,hu₂⟩ := habs _ hu
  have hz' : |⟪(join a b t).z i,(join a b t).x j⟫_ℝ| ≤
      (1+t^2)*(5*Y D y*exp (mu D y (Ioc k j)))*ζ := by
    dsimp only [join];rw [ha.1,hb.1]; exact endDot t hz hz₁ hz₂
  have hg' : |⟪(join a b t).g i,(join a b t).x j⟫_ℝ| ≤ (1+t^2)*1*ζ := by
    dsimp only [join];rw [ha.1,hb.1]; exact endDot t hz hg₁ hg₂
  constructor
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) hq')
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul hz' hu₂ (abs_nonneg _) (by positivity)).trans
    have h₁ := (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 1+t^2)).trans hc
    apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
    exact le_of_eq (by field_simp)
  apply le_add_of_le_of_nonneg _ (mul_nonneg (sq_nonneg _) hq)
  apply (le_abs_self _).trans
  rw [abs_mul]
  apply (mul_le_mul hg' hu₁ (abs_nonneg _) (by positivity)).trans
  have h : ζ*A ≤ height D y k j := by
    apply le_trans _ hm
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 5*exp (mu D y (Ioc k j)))
      (show 0 ≤ ζ*A from mul_nonneg hz.le (by linarith))]
  have h₁ := (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1+t^2)).trans hd
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ (sq_nonneg _))
  exact le_of_eq (by ring)

lemma shortBlock (ha : valid a D y k j (-ζ) s) (hb : valid b D y k j ζ s) (t : ℝ)
    (hw : 1 ≤ Y D y) (hkj : k < j) (hk : 8*Y D y ≤ D.κ)
    (hs : ¬long D y (Ioc k j))
    (he : 5*Y D y*exp (mu D y (Ioc k j)) ≤ (Λ D y)^6*depth D y k j) :
    (join a b t).small D y k j := by
  have h (l : ℕ) (hl : l ∈ Ioc k j) : D.b l < D.κ :=
    ((le_abs_self _).trans (shortBound hs hl)).trans_lt (by linarith)
  have hki := mem_Ico.mpr ⟨le_rfl,hkj⟩
  have hx := ((ha.2.2 k hki).2.2.2.2.2.2.2 h).1
  have hx' := ((hb.2.2 k hki).2.2.2.2.2.2.2 h).1
  intro i hi
  obtain ⟨_,hz,hg⟩ := (ha.2.2 i hi).2.2.2.2.2.2.2 h
  obtain ⟨_,hz',hg'⟩ := (hb.2.2 i hi).2.2.2.2.2.2.2 h
  obtain ⟨h₁,h₂⟩ := absolute ha hb t hw hkj (by positivity) he i hi
  exact ⟨⟨combinePos t hz hz' hx hx',(le_abs_self _).trans h₁⟩,
    ⟨combinePos t hg hg' hx hx',(le_abs_self _).trans h₂⟩⟩

end Join

end
end Manuscript
