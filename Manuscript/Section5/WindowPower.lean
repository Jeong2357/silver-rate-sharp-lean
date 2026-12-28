-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Errors
import Manuscript.Section5.UnitWindows

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

lemma powerDrop {q : ℝ} (hq : 2 ≤ q) (ha : 1 ≤ a) :
    a^(-q) ≤ 2*(a^(1-q)-(a+1)^(1-q)) := by
  have ha' : 0 < a := by linarith
  have h₁ : 0 < a+1 := by linarith
  have h₂ : (a+1)^(1-q)*(a+1) ≤ a^(1-q)*a := by
    rw [← rpow_add_one h₁.ne',← rpow_add_one ha'.ne']
    exact rpow_le_rpow_of_nonpos ha' (by linarith) (by linarith)
  have h₃ : a^(1-q) = a^(-q)*a := by
    rw [show 1-q = -q+1 by ring,rpow_add_one ha'.ne']
  apply le_of_mul_le_mul_right _ h₁
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left ha (rpow_pos_of_pos ha' (-q)).le]

lemma powerWeight {q C : ℝ} (hd : D.std B M) (hc : 0 < C)
    (h : ∀ y ≤ log D.H, weight D y (y+1) (fun _ => 1) ≤ C*D.mass)
    (hq : 2 ≤ q) (hs : 1 ≤ s) (hb : s ≤ b) (hh : b ≤ log D.H) :
    weight D s b (fun v => (log (D.b v))^(-q)) ≤ 2*C*D.mass*s^(1-q) := by
  let G := fun y : ℝ => -2*y^(1-q)
  let f := fun v => |log (D.b v)|^(-q)
  have hp := zero_lt_one.trans_le hs
  have h₁ (y : ℝ) (hy : y ∈ Set.Icc s b) :
      0 ≤ G (y+1)-G y ∧ ∀ v ∈ Icc 1 D.n, 0 < D.b v →
      log (D.b v) ∈ Set.Ioc y (y+1) → f v ≤ G (y+1)-G y := by
    have hy₀ := hp.trans_le hy.1
    have ht : y^(-q) ≤ G (y+1)-G y := by unfold G; linarith [powerDrop hq (hs.trans hy.1)]
    refine ⟨(rpow_pos_of_pos hy₀ _).le.trans ht,?_⟩
    intro v _ _ hv
    rw [show f v = _ from rfl]
    unfold f
    rw [abs_of_pos (hy₀.trans hv.1)]
    exact (rpow_le_rpow_of_nonpos hy₀ hv.1.le (by linarith : -q ≤ 0)).trans ht
  obtain ⟨z,hz,hu⟩ := unitSum hd hc h hb hh (f:=f)
    (fun _ => rpow_nonneg (abs_nonneg _) _) G h₁
  apply le_trans _ (hu.trans (show _ ≤ 2*C*D.mass*s^(1-q) from ?_))
  · apply weightMono hd
    intro v _ _ hv
    unfold f
    rw [abs_of_pos (hp.trans hv.1)]
  have hz' := hp.trans_le (hb.trans hz.1)
  unfold G
  linarith [mul_pos (rpow_pos_of_pos hz' (1-q)) (mul_pos hc (massPos hd))]

end Upper

end
end Manuscript
