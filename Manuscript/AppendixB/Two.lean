-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.RampProof

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Join
variable {D : Data} {k j i : ℕ} {y ζ s t : ℝ}

structure Line where
  x : ℕ → ℝ
  z : ℕ → ℝ
  g : ℕ → ℝ
  q : ℕ → ℝ

def height (D : Data) (y : ℝ) (k j : ℕ) :=
  (1/36:ℝ)*(D.b j)^2*exp (-2*mu D y (Ioc k j))/Y D y
def depth (D : Data) (y : ℝ) (k j : ℕ) := 1/36*D.b j*exp (-mu D y (Ioc k j))
def sign (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0
def valid (a : Line) (D : Data) (y : ℝ) (k j : ℕ) (ζ s : ℝ) :=
  a.x j = ζ ∧ sign (a.x k) = s ∧
  ∀ i ∈ Ico k j, a.x i = a.z i+a.g i ∧
    a.x (i+1) = (1-D.b (i+1))*a.g i+(1-D.b (i+1)/D.κ)*a.z i ∧
    (∀ l ∈ Ico k j, a.g i*a.z l ≤ a.g i*a.z i-a.q i+a.q l) ∧
    depth D y k j ≤ |a.x i| ∧ |a.x i| ≤ 4*Y D y*exp (mu D y (Ioc k j)) ∧ |a.g i| ≤ 1 ∧
    height D y k j ≤ min (a.q i) (a.g i*a.z i-a.q i) ∧
    ((∀ l ∈ Ioc k j, D.b l < D.κ) → 0 ≤ a.x i ∧ 0 ≤ a.z i ∧ 0 ≤ a.g i)

def vec (x u : ℝ) : Plane := WithLp.toLp 2 ![x,u]
lemma dot (x u y v : ℝ) : ⟪vec x u,vec y v⟫_ℝ = x*y+u*v := by
  simp [vec,PiLp.inner_apply,Fin.sum_univ_succ,mul_comm]
lemma normSq (x u : ℝ) : ‖vec x u‖^2 = x^2+u^2 := by
  rw [← real_inner_self_eq_norm_sq,dot,sq,sq]
def join (a b : Line) (t : ℝ) : Block :=
  ⟨1,fun i => vec (a.x i) (t*b.x i),fun i => vec (a.z i) (t*b.z i),
    fun i => vec (a.g i) (t*b.g i),fun i => a.q i+t^2*b.q i⟩

variable {a b : Line}
lemma plus (ha : valid a D y k j (-ζ) s) (hb : valid b D y k j ζ s) (t : ℝ)
    (hi : i ∈ Ico k j) :
    (join a b t).x i = (join a b t).z i+(join a b t).g i ∧
    (join a b t).x (i+1) = (1-D.b (i+1)) • (join a b t).g i+
      (1-D.b (i+1)/D.κ) • (join a b t).z i := by
  obtain ⟨h₁,h₂,_⟩ := ha.2.2 _ hi
  obtain ⟨h₃,h₄,_⟩ := hb.2.2 _ hi
  constructor
  · dsimp only [join]; rw [h₁,h₃,mul_add]; ext l; fin_cases l <;> rfl
  dsimp only [join]; rw [h₂,h₄,mul_add,mul_left_comm t,mul_left_comm t (1-D.b (i+1)/D.κ)]; ext l; fin_cases l <;> rfl

lemma charges (ha : valid a D y k j (-ζ) s) (hb : valid b D y k j ζ s) (t : ℝ)
    (hi : i ∈ Ico k j) :
    (1+t^2)*height D y k j ≤ min ((join a b t).q i) ((join a b t).dual i) := by
  obtain ⟨_,_,_,_,_,_,h₁,_⟩ := ha.2.2 _ hi
  obtain ⟨_,_,_,_,_,_,h₂,_⟩ := hb.2.2 _ hi
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp h₁
  obtain ⟨hb₁,hb₂⟩ := le_min_iff.mp h₂
  dsimp only [Block.dual,join]
  rw [dot]
  exact le_min (by linarith only [ha₁,mul_le_mul_of_nonneg_left hb₁ (sq_nonneg t)])
    (by linarith only [ha₂,mul_le_mul_of_nonneg_left hb₂ (sq_nonneg t)])

end Join

end
end Manuscript
