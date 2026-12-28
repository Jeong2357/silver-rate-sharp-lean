-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.OrdinaryLog
import Manuscript.AppendixB.BadBlock
import Manuscript.AppendixA.PlanarProof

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

def ζ₀ (y L : ℝ) := X y / L^8
def eps (D : Data) (y : ℝ) := 1/Λ D y^3
def zone (D : Data) (y : ℝ) :=
  Arc.params D y ∧ 1000000000 ≤ y ∧ 10000000 ≤ Λ D y ∧
  1000000*√(Y D y)*Λ D y^14 ≤ X y

def planar (D : Data) (y : ℝ) (k j : ℕ) (x g : ℕ → Plane) :=
  planeRun D y k j x g ∧
    (∀ i ∈ Ico k j, (∀ a, 0 ≤ x i a-g i a) ∧ ‖x i-g i‖ ≤ ⟪g i,x i-g i⟫_ℝ ∧
      ‖x i‖ ≤ 400*Y D y ∧ x i 1 ≤ 400*√(Y D y)) ∧
    ‖x k‖ ≤ (1+400/y+400/Λ D y)*(√(Y D y)+P D y/Λ D y+peak D k j)
def vector (v : Plane) (a b : ℝ) : Space 3 := WithLp.toLp 2 ![v 0,v 1,a,b]
def extend (D : Data) (y : ℝ) (j : ℕ) (x : ℕ → Plane) (i : ℕ) : Plane :=
  if i = j then (1-D.b j) • Arc.start (Y D y) else x i

def block (D : Data) (y : ℝ) (j : ℕ) (x g : ℕ → Plane) (a b : Line) (t : ℝ) : Block :=
  ⟨3,fun i => vector (extend D y j x i) (eps D y*a.x i) (t*b.x i),
    fun i => vector (x i-g i) (eps D y*a.z i) (t*b.z i),
    fun i => vector (g i) (eps D y*a.g i) (t*b.g i),
    fun i => ⟪g i,x i-g i⟫_ℝ+(eps D y)^2*a.q i+t^2*b.q i⟩

lemma dot (u v : Plane) (a b c d : ℝ) :
    ⟪vector u a b,vector v c d⟫_ℝ = ⟪u,v⟫_ℝ+a*c+b*d := by
  simp [vector,PiLp.inner_apply,Fin.sum_univ_succ]
  <;> ring

lemma sqNorm (u : Plane) (a b : ℝ) : ‖vector u a b‖^2 = ‖u‖^2+a^2+b^2 := by
  rw [← real_inner_self_eq_norm_sq,dot,real_inner_self_eq_norm_sq,sq a,sq b]

lemma vectorSize (u : Plane) (a b : ℝ) :
    ‖u‖ ≤ ‖vector u a b‖ ∧ |a| ≤ ‖vector u a b‖ ∧
    ‖vector u a b‖ ≤ ‖u‖+|a|+|b| := by
  refine ⟨le_of_sq_le_sq ?_ (norm_nonneg _),le_of_sq_le_sq ?_ (norm_nonneg _),
    le_of_sq_le_sq ?_ (by positivity)⟩
  · rw [sqNorm];linarith [sq_nonneg a,sq_nonneg b]
  · rw [sq_abs,sqNorm];linarith [sq_nonneg ‖u‖,sq_nonneg b]
  rw [sqNorm,← sq_abs a,← sq_abs b]
  nlinarith [norm_nonneg u,abs_nonneg a,abs_nonneg b]

lemma zones : uniform zone := by
  intro B hB
  obtain ⟨s,_,m,_,h⟩ := Arc.parameters B hB
  obtain ⟨s',_,m',_,h'⟩ := Arc.tiny (by norm_num : (0:ℝ)<1000000) B hB
  refine ⟨max 1000000000 (max s s'),by simp,max (10000000^4) (max m m'),le_max_of_le_left (by norm_num),?_⟩
  intro D hd y hy hh
  simp only [max_le_iff] at hy
  refine ⟨h D (weakenStd hd (by simp)) y hy.2.1 hh,hy.1,?_,
    (h' D (weakenStd hd (by simp)) y hy.2.2 hh).2⟩
  have hx : 0 < X y := exp_pos _
  have hk := zero_lt_one.trans hd.1
  apply le_min
  · exact le_trans (by norm_num : (10000000:ℝ) ≤ 1000000000^8) (pow_le_pow_left₀ (by norm_num) hy.1 _)
  have he := ((le_max_left _ _).trans hd.2.2.2.2.1.2.1).trans
    (div_le_div_of_nonneg_left hk.le hx ((lt_log_iff_exp_lt hd.2.1).mp hh).le)
  by_contra! hn
  have ht := pow_lt_pow_left₀ hn (rpow_nonneg (div_nonneg hk.le hx.le) _) (by decide : (4:ℕ) ≠ 0)
  rw [fourth (div_nonneg hk.le hx.le)] at ht
  exact ht.not_ge he

end Four

end
end Manuscript
