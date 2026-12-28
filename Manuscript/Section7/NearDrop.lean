-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Near

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Few
open MeasureTheory
variable {D : Data} {y t B M C s a b x : ℝ} {i j k l : ℕ}

lemma drop (ha : 1 ≤ a) :
    a^((-6:ℝ)/5) ≤ 10*(a^((-1:ℝ)/5)-(a+1)^((-1:ℝ)/5)) := by
  have hp := zero_lt_one.trans_le ha
  have ht : 0 < a+1 := by linarith
  have hh := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ -1/(a+1) from (le_div_iff₀ ht).mpr (by linarith))
    (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num)
  rw [show 1+ -1/(a+1) = a/(a+1) by field_simp;ring,div_rpow hp.le ht.le] at hh
  have hm := mul_le_mul_of_nonneg_left hh (rpow_pos_of_pos hp ((-1:ℝ)/5)).le
  have he : a^((-1:ℝ)/5)*(a^((1:ℝ)/5)/(a+1)^((1:ℝ)/5)) = (a+1)^((-1:ℝ)/5) := by
    rw [← mul_div_assoc,← rpow_add hp,show (-1:ℝ)/5+1/5=0 by norm_num,rpow_zero,one_div,
      show (-1:ℝ)/5 = -(1/5) by ring,rpow_neg ht.le]
  rw [he] at hm
  have hr := mul_le_mul_of_nonneg_right hm ht.le
  rw [mul_assoc (a^((-1:ℝ)/5)),add_mul,mul_assoc (1/5:ℝ),div_mul_cancel₀ _ ht.ne'] at hr
  rw [show (-6:ℝ)/5 = -1/5-1 by norm_num,rpow_sub_one hp.ne']
  apply le_of_mul_le_mul_right _ ht
  rw [mul_add (_ / a),div_mul_cancel₀ _ hp.ne']
  linarith [div_le_self (rpow_pos_of_pos hp ((-1:ℝ)/5)).le ha]

lemma nearSum (hd : D.std B M) (hc : 0 < C)
    (h : ∀ y ≤ log D.H, weight D y (y+1) (fun _ => 1) ≤ C*D.mass)
    (hs : 1 ≤ s) (hb : s ≤ b) (hh : b ≤ log D.H) :
    weight D s b (fun v => (log (D.b v))^((-6:ℝ)/5)) ≤ 10*C*D.mass*s^((-1:ℝ)/5) := by
  let G := fun y : ℝ => -10*y^((-1:ℝ)/5)
  let f := fun v => |log (D.b v)|^((-6:ℝ)/5)
  have hp := zero_lt_one.trans_le hs
  have h₁ (y : ℝ) (hy : y ∈ Set.Icc s b) :
      0 ≤ G (y+1)-G y ∧ ∀ v ∈ Icc 1 D.n, 0 < D.b v →
      log (D.b v) ∈ Set.Ioc y (y+1) → f v ≤ G (y+1)-G y := by
    have hy₀ := hp.trans_le hy.1
    have ht : y^((-6:ℝ)/5) ≤ G (y+1)-G y := by unfold G; linarith [drop (hs.trans hy.1)]
    refine ⟨(rpow_pos_of_pos hy₀ _).le.trans ht,?_⟩
    intro v _ _ hv
    unfold f
    rw [abs_of_pos (hy₀.trans hv.1)]
    exact (rpow_le_rpow_of_nonpos hy₀ hv.1.le (by norm_num : (-6:ℝ)/5 ≤ 0)).trans ht
  obtain ⟨z,hz,hu⟩ := Upper.unitSum hd hc h hb hh (f:=f)
    (fun _ => rpow_nonneg (abs_nonneg _) _) G h₁
  apply le_trans _ (hu.trans (show _ ≤ 10*C*D.mass*s^((-1:ℝ)/5) from ?_))
  · apply Upper.weightMono hd
    intro v _ _ hv
    unfold f
    rw [abs_of_pos (hp.trans hv.1)]
  have hz' := hp.trans_le (hb.trans hz.1)
  unfold G
  linarith [mul_pos (rpow_pos_of_pos hz' ((-1:ℝ)/5)) (mul_pos hc (massPos hd))]

end Few

end
end Manuscript
