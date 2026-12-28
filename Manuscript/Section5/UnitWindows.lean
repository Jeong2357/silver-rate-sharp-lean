-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.UpperEnds

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

def window (D : Data) (a b : ℝ) (σ : ℕ) :=
  (Icc 1 σ).filter fun v => 0 < D.b v ∧ log (D.b v) ∈ Set.Ioc a b

lemma addWeight (D : Data) (hab : a ≤ b) (hbt : b ≤ t) (f : ℕ → ℝ) :
    weight D a t f = weight D a b f + weight D b t f := by
  have he (σ : ℕ) : window D a t σ = window D a b σ ∪ window D b t σ := by
    ext i
    simp only [window,mem_filter,Set.mem_Ioc,mem_union]
    grind
  have hd (σ : ℕ) : Disjoint (window D a b σ) (window D b t σ) := by
    apply disjoint_left.mpr
    intro i h₁ h₂
    exact (mem_filter.mp h₂).2.2.1.not_ge (mem_filter.mp h₁).2.2.2
  rw [weight,weight,weight,← avgSum]
  apply congrArg (Data.avg D)
  funext i
  exact (congrArg (fun J => ∑ v ∈ J, D.b v^r*f v) (he i)).trans (sum_union (hd i))

lemma weightMono (hd : D.std B M) {f g : ℕ → ℝ} (h : ∀ v ∈ Icc 1 D.n,
    0 < D.b v → log (D.b v) ∈ Set.Ioc a b → f v ≤ g v) :
    weight D a b f ≤ weight D a b g := by
  apply avgMono hd.2.2.2.2.2.1.1
  intro i hi
  apply sum_le_sum
  intro v hv
  obtain ⟨hj,hp,hl⟩ := mem_filter.mp hv
  exact mul_le_mul_of_nonneg_left (h v (Icc_subset_Icc_right hi hj) hp hl)
    (rpow_pos_of_pos hp r).le

lemma weightRange (hd : D.std B M) {f : ℕ → ℝ} (h : ∀ v, 0 ≤ f v) (hbt : b ≤ t) :
    weight D a b f ≤ weight D a t f := by
  apply avgMono hd.2.2.2.2.2.1.1
  intro i _
  apply sum_le_sum_of_subset_of_nonneg
  · intro v hv
    obtain ⟨hj,hp,hl,hu⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hj,hp,hl,hu.trans hbt⟩
  intro v hv _
  exact mul_nonneg (rpow_pos_of_pos (mem_filter.mp hv).2.1 _).le (h _)

lemma unitSum (hd : D.std B M) {C : ℝ} (_hc : 0 < C)
    (h : ∀ y ≤ log D.H, weight D y (y+1) (fun _ => 1) ≤ C*D.mass)
    (hs : s ≤ b) (hb : b ≤ log D.H) {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (G : ℝ → ℝ)
    (hg : ∀ y ∈ Set.Icc s b, 0 ≤ G (y+1)-G y ∧
      ∀ v ∈ Icc 1 D.n, 0 < D.b v → log (D.b v) ∈ Set.Ioc y (y+1) → f v ≤ G (y+1)-G y) :
    ∃ z ∈ Set.Icc b (b+1), weight D s b f ≤ (G z-G s)*(C*D.mass) := by
  let n := ⌈b-s⌉₊
  have hn : b ≤ s+n := by linarith [show b-s ≤ (n:ℝ) from Nat.le_ceil _]
  have hm : s+n ≤ b+1 := by linarith [show (n:ℝ) < b-s+1 from Nat.ceil_lt_add_one (by linarith)]
  refine ⟨s+n,⟨hn,hm⟩,(weightRange hd hf hn).trans ?_⟩
  suffices ∀ k : ℕ, s+k ≤ b+1 → weight D s (s+k) f ≤ (G (s+k)-G s)*(C*D.mass) from this n hm
  intro k
  induction k with
  | zero =>
    intro _
    simp [weight,Data.avg,expectation]
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    intro hk
    obtain ⟨h₁,h₂⟩ := hg (s+k) ⟨le_add_of_nonneg_right (Nat.cast_nonneg _),by linarith⟩
    rw [addWeight D (le_add_of_nonneg_right (Nat.cast_nonneg k)) (by linarith)]
    have hu := weightMono (f:=f) (g:=fun _ => G (s+k+1)-G (s+k)) hd h₂
    have he : ∀ z : ℝ, weight D (s+k) (s+k+1) (fun _ => z) =
        z*weight D (s+k) (s+k+1) (fun _ => 1) := by
      intro z
      rw [weight,weight,← avgMul]
      simp only [sum_mul,mul_one,mul_comm z]
    rw [he] at hu
    linarith only [ih (by linarith),hu,mul_le_mul_of_nonneg_left (h (s+k) (by linarith)) h₁]

end Upper

end
end Manuscript
