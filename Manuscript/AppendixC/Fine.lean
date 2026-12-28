-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Interpolate

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def fine (D : Data) (y A : ℝ) (a : Five) :=
  precise D y A a ∧ e A y ≤ 1/1000000000

lemma finer (ha : 0 < A) : forFive (fun D y a => fine D y A a) A := by
  intro B hb
  obtain ⟨s,hs,M,hm,h⟩ := precision ha B hb
  refine ⟨max s ((1000000000*(A+100))^50),hs.trans (le_max_left _ _),M,hm,?_⟩
  intro D hd t ht y hy a hv
  obtain ⟨hy',hy₁⟩ := max_le_iff.mp hy.1
  refine ⟨h D hd t ht y ⟨hy',hy.2⟩ a hv,?_⟩
  have hq := rpow_le_rpow (by positivity) hy₁ (by norm_num : (0:ℝ) ≤ 1/50)
  rw [← rpow_natCast_mul (by positivity : 0 ≤ 1000000000*(A+100))] at hq
  norm_num at hq
  unfold e δ
  have hp₀ := rpow_pos_of_pos (by linarith : 0 < y) ((1:ℝ)/50)
  rw [show (-1:ℝ)/50 = -(1/50) by ring,rpow_neg (by linarith : 0 ≤ y),← div_eq_mul_inv,
    div_le_div_iff₀ hp₀ (by norm_num)]
  linarith

def scale (a : Five) (D : Data) (y : ℝ) (v : Fin 5) :=
  sumPos D a.u.k a.u.j/|a.init D y v|
lemma scaleRange (h : fine D y A a) (v : Fin 5) :
    scale a D y v ∈ Set.Icc (999/1000:ℝ) (1001/1000) := by
  obtain ⟨hl,hu⟩ := abs_le.mp (normRatio h.1 v)
  unfold scale
  constructor <;> linarith [h.2]

lemma rhoPrecise : 2414/1000 < rho ∧ rho < 2415/1000 := by
  constructor <;> nlinarith [rho_sq,rho_gt_two]

lemma equalFactor (h : a.valid D y A) (l : Fin 3) (v : Fin 5)
    (hm : point a.u l ∉ subsets a.u v) :
    a.G D l.castSucc v = a.G D l.succ v := by
  have he : a.factor D v (point a.u l) = 1 := if_neg hm
  fin_cases l
  · change a.factor D v a.u.a = 1 at he
    change a.factor D v a.u.a * _ = _
    rw [he,one_mul];rfl
  · change a.factor D v a.u.b = 1 at he
    change a.factor D v a.u.b * _ = _
    rw [he,one_mul];rfl
  exact he

lemma closeG (h : fine D y A a) (l : Fin 4) (v : Fin 5) :
    |a.G D l v - ideal l v| ≤ 1/1000 :=
  (table h.1 l v).trans (by linarith [h.2])

lemma gZero (a : Five) (D : Data) (l : Fin 4) : a.G D l 0 = 1 := by
  fin_cases l <;> simp [Five.G,Five.factor,subsets]

end SeqFive

end
end Manuscript
