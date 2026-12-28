-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Peak

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Geometry
variable {y a b s t : ℝ}

lemma facts (hy : (1000:ℝ)^50 ≤ y) : 0 < err y ∧ err y ≤ margin y/500 ∧
    err y ≤ 1/100 ∧ rho+1 < rho^2 ∧ 2 < rho ∧ rho < 49/20 ∧ rho^2+2*err y ≤ 6 := by
  obtain ⟨_,hm,hm',_⟩ := small hy
  unfold err
  have h := rho_sq
  have h' := rho_gt_two
  refine ⟨by positivity,by nlinarith,by nlinarith,by linarith,h',by nlinarith,?_⟩
  have ht : rho < 49/20 := by nlinarith
  nlinarith

lemma nearPeak (hy : (1000:ℝ)^50 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hs : |s-rho*a| ≤ err y*a) (ht : |s-rho^2*b| ≤ 2*err y*b) :
    b ≤ a ∧ |rho*b-a| ≤ 2*err y*a := by
  obtain ⟨he,_,he',hr,hp,_⟩ := facts hy
  rw [abs_le] at hs ht
  have hba : b ≤ a := by
    by_contra! h
    have hh : 0 < rho^2-2*err y := by linarith
    linarith [mul_pos (sub_pos.mpr h) hh,
      mul_pos (show 0 < rho^2-rho-3*err y by linarith) ha]
  have h₁ := mul_le_mul_of_nonneg_left hba he.le
  have h₂ := mul_pos (show 0 < 2*rho-3 by linarith) (mul_pos he ha)
  refine ⟨hba,abs_le.mpr ⟨?_,?_⟩⟩
  · apply le_of_mul_le_mul_left _ Sharp.pos
    linarith
  apply le_of_mul_le_mul_left _ Sharp.pos
  linarith

lemma lowerSide (hy : (1000:ℝ)^50 ≤ y) (ha : X y/rho^2 < a)
    (hs : |s-rho*a| ≤ err y*a) : δ y*X y < s := by
  have hx : 0 < X y := exp_pos _
  obtain ⟨_,_,_,hd⟩ := small hy
  obtain ⟨_,_,he,_,hr,_,hr'⟩ := facts hy
  have hp := (div_pos hx (pow_pos Sharp.pos 2)).trans ha
  have ht := (div_lt_iff₀ (pow_pos Sharp.pos 2)).mp ha
  have hs' := (abs_le.mp hs).1
  have hg := mul_lt_mul_of_pos_right (show rho^2 < 10 by linarith [(facts hy).1]) hp
  linarith [mul_le_mul_of_nonneg_right hd hx.le,
    mul_pos (show 0 < rho-err y-1 by linarith) hp]

lemma down (hy : (1000:ℝ)^50 ≤ y) (ha : 0 < a)
    (h : |rho*b-a| ≤ 2*err y*a) {u : ℝ} (hu : margin y/2 ≤ u) (hu' : u ≤ margin y)
    (ht : 0 < t) (hl : (1+u)*t < a) :
    (1+u/2)*(t/rho) < b := by
  have hp := Sharp.pos
  obtain ⟨_,hm,hm',_⟩ := small hy
  obtain ⟨he,he',he₀,_⟩ := facts hy
  have hh := mul_lt_mul_of_pos_left hl (show 0 < 1-2*err y by linarith)
  have h₁ : 1+u/2 ≤ (1-2*err y)*(1+u) := by
    nlinarith [mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) he.le]
  rw [← mul_div_assoc, div_lt_iff₀ hp]
  linarith [mul_le_mul_of_nonneg_right h₁ ht.le,(abs_le.mp h).1]

lemma up (hy : (1000:ℝ)^50 ≤ y) (ha : 0 < a)
    (h : |rho*b-a| ≤ 2*err y*a) {u : ℝ} (hu : margin y/2 ≤ u) (hu' : u ≤ margin y)
    (hl : (1+u)*a < t) :
    (1+u/2)*b < t/rho := by
  obtain ⟨_,hm,hm',_⟩ := small hy
  obtain ⟨he,he',_⟩ := facts hy
  have hh := mul_le_mul_of_nonneg_left (abs_le.mp h).2 (show 0 ≤ 1+u/2 by linarith)
  have h₁ : (1+u/2)*(1+2*err y) ≤ 1+u := by
    nlinarith [mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) he.le]
  rw [lt_div_iff₀ Sharp.pos]
  linarith [mul_le_mul_of_nonneg_right h₁ ha.le]

lemma shapeChild (hy : (1000:ℝ)^50 ≤ y) (ha : 0 < a) (hb : 0 < b)
    (hc : |rho*b-a| ≤ 2*err y*a) :
    |b-a/rho| ≤ 20*y^((-2:ℝ)/5)*(a/rho) := by
  have ht := mul_pos (facts hy).1 ha
  apply le_of_mul_le_mul_left _ Sharp.pos
  rw [← abs_of_pos Sharp.pos,←abs_mul,abs_of_pos Sharp.pos,mul_sub,mul_div_cancel₀ _ Sharp.pos.ne',
    mul_left_comm rho,mul_div_cancel₀ _ Sharp.pos.ne']
  rw [errEq (small hy).1] at hc ht
  linarith

lemma shapeSide (hy : (1000:ℝ)^50 ≤ y) (ha : 0 < a) (hb : b ≤ a)
    (hc : |rho*b-a| ≤ 2*err y*a) (hs : |s-rho*b| ≤ err y*b) :
    |s-a| ≤ 20*y^((-2:ℝ)/5)*a := by
  have ht := mul_le_mul_of_nonneg_left hb (facts hy).1.le
  have hp := mul_pos (facts hy).1 ha
  rw [abs_le] at hs hc ⊢
  rw [errEq (small hy).1] at hs hc ht hp
  constructor <;> linarith

lemma shapeLast (hy : (1000:ℝ)^50 ≤ y) (ha : 0 < a) (hb : b ≤ a)
    (hc : |rho*b-a| ≤ 2*err y*a) (hs : |rho*s-b| ≤ 2*err y*b) :
    |s-a/rho^2| ≤ 20*y^((-2:ℝ)/5)*(a/rho^2) := by
  have hp := (facts hy).1
  have ht := (facts hy).2.2.2.2.2.1
  have h₁ := mul_le_mul_of_nonneg_left hb hp.le
  have h₂ := mul_pos (show 0 < 4-rho by linarith) (mul_pos hp ha)
  have h₃ := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 Sharp.pos.le
  have h₄ := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 Sharp.pos.le
  have h₅ := mul_le_mul_of_nonneg_left h₁ Sharp.pos.le
  rw [abs_le] at hc
  have he : 20*y^((-2:ℝ)/5)=10*err y := by rw [errEq (small hy).1];ring
  have hr := pow_pos Sharp.pos 2
  rw [he,abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hr
    rw [mul_neg,mul_left_comm (rho^2),mul_div_cancel₀ _ hr.ne',mul_sub,mul_div_cancel₀ _ hr.ne']
    linarith
  apply le_of_mul_le_mul_left _ hr
  rw [mul_left_comm (rho^2),mul_div_cancel₀ _ hr.ne',mul_sub,mul_div_cancel₀ _ hr.ne']
  linarith
end Geometry

end
end Manuscript
