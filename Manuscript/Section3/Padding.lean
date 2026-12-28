-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Normalize

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {n : ℕ}

def padded (h : Fin n → ℝ) (m : ℕ) := Fin.append h (fun _ : Fin m => (0 : ℝ))
def shift (m : ℕ) (i : Time n) : Time (n+m) := ⟨i.val,by have := i.isLt; omega⟩
def padLaw (w : Time n → ℝ) (m : ℕ) (j : Time (n+m)) :=
  ∑ i, if shift m i = j then w i else 0

lemma padTake (h : Fin n → ℝ) (m : ℕ) (i : Time n) :
    (List.ofFn (padded h m)).take (shift m i).val = (List.ofFn h).take i.val := by
  rw [padded,List.ofFn_add]
  have he (i : Fin n) : Fin.append h (fun _ : Fin m => (0:ℝ)) (Fin.castLE (Nat.le_add_right _ _) i) = h i := Fin.append_left _ _ i
  simp only [he,Fin.append_right,shift]
  apply List.take_append_of_le_length
  simp [Nat.le_of_lt_succ i.isLt]

lemma padExpect (w : Time n → ℝ) (m : ℕ) (F : Time (n+m) → ℝ) :
    expectation (padLaw w m) F = expectation w (fun i => F (shift m i)) := by
  unfold expectation padLaw
  simp_rw [sum_mul]
  rw [sum_comm]
  simp [ite_mul]

lemma padCount (h : Fin n → ℝ) (w : Time n → ℝ) (m : ℕ) (u : ℝ) :
    N (padded h m) (padLaw w m) u = N h w u := by
  simp only [N,padExpect,count,padTake]

lemma padRandom {κ ε : ℝ} {h : Fin n → ℝ} {w : Time n → ℝ}
    (hw : random κ ε h w) (m : ℕ) : random κ ε (padded h m) (padLaw w m) := by
  refine ⟨⟨fun j => sum_nonneg (fun i _ => ite_nonneg (hw.1.1 _) le_rfl),?_⟩,?_⟩
  · unfold padLaw
    rw [sum_comm]
    simp [hw.1.2]
  intro u
  rw [padExpect]
  simp only [distSq,iterate,padTake]
  exact hw.2 u

end
end Manuscript
