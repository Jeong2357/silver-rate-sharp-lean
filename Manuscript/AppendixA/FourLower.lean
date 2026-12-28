-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourGrad

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Four
open Join
variable {D : Data} {y B M s t ζ : ℝ} {i j k l w : ℕ}
variable {x g : ℕ → Plane} {a b : Line}

lemma lowerPlane (h : zone D y) (hx : planar D y k j x g)
    (hw : w ∈ Ioo k j) (hh : 1 < D.b w) :
    D.b w-1000000000*sumNeg D k w ≤ ‖x k‖ := by
  obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hw
  have hi : w-1 ∈ Ico k j := mem_Ico.mpr (by omega)
  let v := g (w-1)
  have hv : ∀ m, 0 ≤ v m := Arc.nonneg (hx.1.2.1 _ hi).2.1
  have hb : 1 ≤ ‖v‖ := beforeLarge hx hw hh
  have hp := zero_lt_one.trans_le hb
  have hu := telescope h hx v hv (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  rw [show Ioc k (w-1) = Ioo k w by ext; simp;omega] at hu
  have ht := innerPos hv (v:=x w) (fun m => ((hx.1.2.1 w (mem_Ico.mpr ⟨h₁.le,h₂⟩)).1 m).le)
  rw [hx.1.2.2 w hw,inner_sub_right,real_inner_smul_right] at ht
  have hs : ‖v‖ ≤ ⟪v,planeGrad D.κ (x (w-1)) (g (w-1))⟫_ℝ := by
    apply le_trans _ (gradDot h hx hi v hv).1
    change ‖v‖ ≤ ⟪v,v⟫_ℝ
    rw [real_inner_self_eq_norm_sq];nlinarith
  apply le_of_mul_le_mul_left _ hp
  unfold sumNeg
  linarith only [hu,ht,mul_le_mul_of_nonneg_left hs (zero_lt_one.trans hh).le,
    real_inner_le_norm v (x k)]

lemma save (hy : 1000000000 ≤ y) :
    2800/y ≤ y^((-1:ℝ)/5)/14 := by
  have hp : 0 < y := by linarith
  have hu : (39200:ℝ) ≤ y^((4:ℝ)/5) := by
    by_contra! hh
    have he := pow_lt_pow_left₀ hh (by positivity) (by decide : (5:ℕ) ≠ 0)
    rw [← rpow_mul_natCast hp.le,show (4:ℝ)/5*(↑(5:ℕ))=↑(4:ℕ) by norm_num,rpow_natCast] at he
    linarith only [he,pow_le_pow_left₀ (by norm_num) hy 4]
  rw [show (4:ℝ)/5=(-1:ℝ)/5+1 by norm_num,rpow_add hp,rpow_one] at hu
  rw [div_le_iff₀ hp]
  linarith

end Four

end
end Manuscript
