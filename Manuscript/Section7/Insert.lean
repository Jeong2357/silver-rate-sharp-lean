-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Cubic

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def d (y : ℝ) := y^((-2:ℝ)/5)
def term (D : Data) (y : ℝ) (w u : ℕ) :=
  log (D.b u/(sumPos D w u + P D y/6))

lemma errors (h : fine D y A a) :
    0 < d y ∧ d y ≤ 1/1000 ∧ Geometry.err y = 2*d y := by
  obtain ⟨hy,_,hm,_⟩ := Geometry.small h.1.2.2.1
  have hp := zero_lt_one.trans_le hy
  exact ⟨rpow_pos_of_pos hp _,(rpow_le_rpow_of_exponent_le hy
    (by norm_num : (-2:ℝ)/5 ≤ -1/5)).trans hm,Geometry.errEq hy⟩

lemma smallP (hy : 1 ≤ y) (hl : Λ D y = y^8) :
    P D y = y^(-8:ℤ)*X y ∧ P D y ≤ d y*X y := by
  have he : P D y = y^(-8:ℤ)*X y := by
    rw [P,hl,zpow_neg];norm_num;ring
  refine ⟨he,?_⟩
  rw [he,← rpow_intCast]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hy (by norm_num)) (exp_pos _).le

lemma around {s b m P e : ℝ} (hb : 0 < b) (hm : 2 ≤ m) (he : 0 < e)
    (he' : e ≤ 1/1000) (hp : 0 ≤ P) (hp' : P ≤ 6*e*b)
    (hs : |s-m*b| ≤ 4*e*b) :
    |log (s+P/6)-log b-log m| ≤ 5*e := by
  have hm' : 0 < m := by linarith
  have ht := abs_le.mp hs
  have hu : b ≤ s+P/6 := by nlinarith
  have hv : b ≤ b*m := by nlinarith
  rw [sub_sub,← log_mul hb.ne' hm'.ne',abs_le]
  constructor
  · have hh := logGap (hb.trans_le hv) (hb.trans_le hu)
      (show b*m-(s+P/6) ≤ 5*e*(s+P/6) by nlinarith)
    linarith
  exact logGap (hb.trans_le hu) (hb.trans_le hv) (by nlinarith)

lemma insertionCost {w u v : ℕ} (h : fine D y A a) (hl : Λ D y = y^8)
    (hm : v ∈ ({a.u.a,a.u.b,a.u.c} : Finset ℕ))
    (hw : before D v = w) (hu : afterCut D v = u) (hx : 0 < D.b u) :
    |term D y w v+term D y v u-term D y w u| ≤ 15*d y := by
  obtain ⟨ht,_,hs⟩ := pivotCost h.1 hm
  have hp := h.1.2.2.2.2.1
  have hy := (Geometry.small h.1.2.2.1).1
  obtain ⟨he,he',heq⟩ := errors h
  have hb : 0 < D.b v := by linarith [show 0 < X y from exp_pos _]
  have hm' : P D y ≤ 6*d y*D.b v := by nlinarith [(smallP hy hl).2]
  unfold Geometry.balanced at hs
  rw [hw,hu,heq] at hs
  have h₁ := around hb rho_gt_two.le he he' (by linarith : 0 ≤ P D y) hm'
    (show |sumPos D w v-rho*D.b v| ≤ 4*d y*D.b v by nlinarith [hs.1])
  have h₂ := around hb rho_gt_two.le he he' (by linarith : 0 ≤ P D y) hm'
    (show |sumPos D v u-rho*D.b v| ≤ 4*d y*D.b v by nlinarith [hs.2.1])
  have h₃ := around hb (by linarith [rho_gt_two,rho_sq] : 2 ≤ rho^2) he he'
    (by linarith : 0 ≤ P D y) hm'
    (show |sumPos D w u-rho^2*D.b v| ≤ 4*d y*D.b v by linarith [hs.2.2])
  rw [log_pow] at h₃
  push_cast at h₃
  have nz (i j : ℕ) : sumPos D i j+P D y/6 ≠ 0 := by linarith [posSum D i j]
  unfold term
  rw [log_div hb.ne' (nz _ _),log_div hx.ne' (nz _ _),log_div hx.ne' (nz _ _),abs_le]
  constructor <;> linarith only [abs_le.mp h₁,abs_le.mp h₂,abs_le.mp h₃]

end SeqFive

end
end Manuscript
