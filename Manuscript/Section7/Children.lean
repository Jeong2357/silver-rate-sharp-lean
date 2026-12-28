-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Relations

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Geometry
variable {D : Data} {y t : ℝ} {k j a b : ℕ}

def piece (D : Data) (y t : ℝ) (a b : ℕ) :=
  |sumPos D a b-t| ≤ 20*y^((-2:ℝ)/5)*t ∧
  (∃ i ∈ Ioo a b, (∀ v ∈ Ioo a b, D.b v ≤ D.b i) ∧
    |D.b i-t/rho^2| ≤ 20*y^((-2:ℝ)/5)*(t/rho^2)) ∧
  ∀ v ∈ Ioo a b, D.b v < X y/rho^2

def child (D : Data) (y t : ℝ) (a b u : ℕ) :=
  u ∈ Ioo a b ∧ X y/rho^2 < D.b u ∧ D.b u < X y/rho ∧
  before D u = a ∧ afterCut D u = b ∧
  |D.b u-t/rho| ≤ 20*y^((-2:ℝ)/5)*(t/rho) ∧
  piece D y t a u ∧ piece D y t u b

lemma leaf (h₂ : G2 D y k j) (h₃ : G3 D y k j) (hj : j ≤ D.n)
    (ha : k ≤ a) (hb : b ≤ j) (hy : (1000:ℝ)^50 ≤ y)
    (he : edges D a b) {x : ℝ} (ht : 0 < t) (hx : x ≤ t)
    (hlo : X y/rho^2 < x) (hhi : (1+margin y/2)*x < X y/rho)
    (hn : |rho*x-t| ≤ 2*err y*t)
    (hs : |sumPos D a b-rho*x| ≤ err y*x) : piece D y t a b := by
  obtain ⟨h₀,hm,_,_⟩ := small hy
  obtain ⟨v,hv,_,_,hp,_,_,_,htot⟩ :=
    pick h₂ h₃ hj ha hb (lowerSide hy hlo hs) h₀ he
  have hxp := (div_pos (show 0 < X y from exp_pos _) (pow_pos Sharp.pos 2)).trans hlo
  have hnear := (nearPeak hy hxp hp hs htot).2
  refine ⟨shapeSide hy ht hx hn hs,⟨v,hv.1,hv.2.1,shapeLast hy ht hx hn hnear⟩,?_⟩
  have hh := up hy hxp hnear le_rfl (by linarith) hhi
  rw [show X y/rho/rho=X y/(rho*rho) by ring] at hh
  intro u hu
  apply lt_of_le_of_lt (hv.2.1 _ hu)
  rw [sq]
  linarith [mul_pos hm hp]

lemma middle (h₂ : G2 D y k j) (h₃ : G3 D y k j) (hj : j ≤ D.n)
    (ha : k ≤ a) (hb : b ≤ j) (hy : (1000:ℝ)^50 ≤ y)
    (he : edges D a b)
    (hlo : (1+margin y/2)*(X y/rho) < t) (hhi : (1+margin y)*t < X y)
    (hs : |sumPos D a b-rho*t| ≤ err y*t) : ∃ u, child D y t a b u := by
  obtain ⟨h₀,hm,_,_⟩ := small hy
  have hx : 0 < X y := exp_pos _
  have hq := div_pos hx Sharp.pos
  have h₁ : X y/rho < t := (lt_mul_of_one_lt_left hq (by linarith)).trans hlo
  have ht := hq.trans h₁
  have h₂' := (Runs.threshold (l:=1) (by decide) y)
  rw [pow_one] at h₂'
  obtain ⟨u,hu,hpre,hpost,hp,_,hL,hR,htot⟩ :=
    pick h₂ h₃ hj ha hb (lowerSide hy (h₂'.trans_lt h₁) hs) h₀ he
  have hnear := nearPeak hy ht hp hs htot
  have hlow := down hy ht hnear.2 le_rfl (by linarith) hq hlo
  rw [show X y/rho/rho=X y/(rho*rho) by ring] at hlow
  have hlow' : X y/rho^2 < D.b u := by
    have hh := div_pos hx (pow_pos Sharp.pos 2)
    apply lt_of_le_of_lt (le_mul_of_one_le_left hh.le (by linarith : 1 ≤ 1+margin y/2/2))
    rw [sq]
    exact hlow
  have hhigh := up hy ht hnear.2 (by linarith) le_rfl hhi
  have hhigh' : D.b u < X y/rho := by linarith [mul_pos hm hp]
  obtain ⟨h₃',h₄'⟩ := childEdges he hu
  obtain ⟨hau,hub⟩ := mem_Ioo.mp hu.1
  exact ⟨u,hu.1,hlow',hhigh',hpre,hpost,shapeChild hy ht hp hnear.2,
    leaf h₂ h₃ hj ha (hub.le.trans hb) hy h₃' ht hnear.1 hlow' hhigh hnear.2 hL,
    leaf h₂ h₃ hj (ha.trans hau.le) hb hy h₄' ht hnear.1 hlow' hhigh hnear.2 hR⟩

lemma firstPeak (hy : (1000:ℝ)^50 ≤ y) (hj : j ∈ cuts D y)
    (hk : k = prev (cuts D y) j) (h₂ : G2 D y k j) (h₃ : G3 D y k j) :
    sumPos D k j ≤ 6*X y ∧ ∃ v ∈ Ioo k j, before D v = k ∧ afterCut D v = j ∧
    X y/rho < D.b v ∧ (∃ a, child D y (D.b v) k v a) ∧ ∃ b, child D y (D.b v) v j b := by
  obtain ⟨h₀,hm,_,hd⟩ := small hy
  have hx : 0 < X y := exp_pos _
  obtain ⟨he,w,hw,hs⟩ := edgeMass hj hk h₃ hy
  have hjn := (mem_Icc.mp (mem_filter.mp hj).1).2
  have hw' := (lt_mul_of_one_lt_left hx (by linarith : 1 < 1+margin y)).trans hw
  have hw₀ := hx.trans hw'
  have hi : 2*X y ≤ sumPos D k j := by
    have hr : 21/10 < rho := by nlinarith [rho_sq,rho_gt_two]
    have hf := (facts hy).2.2.1
    linarith [(abs_le.mp hs).1,mul_pos (show 0 < rho-err y-2 by linarith) hw₀]
  have hlt : δ y*X y < sumPos D k j := by
    linarith [mul_le_mul_of_nonneg_right hd hx.le]
  obtain ⟨v,hv,hpre,hpost,hp,hg,hL,hR,htot⟩ := pick h₂ h₃ hjn le_rfl le_rfl hlt h₀ he
  have hmax := inside hj hk v hv.1
  have hlo := down hy hw₀ (nearPeak hy hw₀ hp hs htot).2 (by linarith) le_rfl hx hw
  have hhi := sepUpper hp hmax hg
  have hh := (facts hy).2.2.2.2.2.2
  have hsum : sumPos D k j ≤ 6*X y := by
    linarith [(abs_le.mp htot).2,mul_le_mul_of_nonneg_right hh hp.le]
  obtain ⟨h₁,h₄⟩ := childEdges he hv
  obtain ⟨hkv,hvj⟩ := mem_Ioo.mp hv.1
  exact ⟨hsum,v,hv.1,hpre,hpost,(lt_mul_of_one_lt_left (div_pos hx Sharp.pos)
    (by linarith)).trans hlo,middle h₂ h₃ hjn le_rfl hvj.le hy h₁ hlo hhi hL,
    middle h₂ h₃ hjn hkv.le le_rfl hy h₄ hlo hhi hR⟩
end Geometry

end
end Manuscript
