-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.FiveInner

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma endError {B M t : ℝ} (hd : D.std B M) (ht : star t D.H)
    (hy : (1000:ℝ)^50 ≤ y) (hy' : y ≤ t) (h : a.valid D y A) :
    |a.hbar D y-D.b a.u.j| ≤ 2*y^(-8:ℤ)*D.b a.u.j := by
  obtain ⟨hw,hk,_,hp,_⟩ := Back.sizeY hd ht hy hy'
  have h₁ : 1 ≤ y := le_trans (by norm_num) hy
  have hx : 0 < X y := exp_pos _
  have h₂ := (mem_filter.mp h.1.1.2.1).2
  have hj := hx.trans h₂
  have hh : D.b a.u.j ≤ Y D y := by
    apply (le_abs_self _).trans
    apply shortBound h.1.2.2.1.1.1
    obtain ⟨he,_,hu,hv,hw,hz,_⟩ := h.1.1
    rw [← he]
    exact mem_Ioc.mpr ⟨by omega,le_rfl⟩
  have h₃ : 0 < D.κ := by linarith
  have h₄ := div_nonneg hj.le h₃.le
  have h₅ : D.b a.u.j/D.κ ≤ 1 := (div_le_one h₃).mpr (by linarith)
  have hl := (scaleCentral D t ht (by linarith [hd.2.2.1,hd.2.1]) y ⟨h₁,hy'⟩).2
  have hm : P D y ≤ y^(-8:ℤ)*D.b a.u.j := by
    rw [P,hl,zpow_neg]
    norm_num
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_left h₂.le (by positivity)
  rw [Five.hbar,abs_le]
  constructor <;> nlinarith

end SeqFive

end
end Manuscript
