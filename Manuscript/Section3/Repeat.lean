-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.ConvexRate

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {κ ε L : ℝ} {n : ℕ} {h : Fin n → ℝ}

lemma bestToLast (L : ℝ) (h : Fin n → ℝ) : R L h true ≤ R L h false := by
  refine iSup_le fun u => iSup_le fun hx => le_iSup_of_le u (le_iSup_of_le hx ?_)
  simp only [Bool.false_eq_true,if_false,if_true]
  exact iInf_le (fun i : Time n => ENNReal.ofReal (ratio h u i.val)) (Fin.last n)

lemma nonemptySchedule (hk : 1 ≤ κ) (hL : 0 < L) (he : ε < 1) {v : Bool}
    (hg : guarantee κ L ε h v) : 1 ≤ n := by
  by_contra! hn
  have h₀ : n = 0 := by omega
  subst n
  let u := Reduction.toTrial (Reduction.quadraticInstance κ 1
    (by rw [div_le_iff₀ (by linarith)];linarith) zero_le_one le_rfl)
  obtain ⟨i,_,hi⟩ := guaranteeScale hL h hg u
  have hh : i.val = 0 := by have := i.isLt; omega
  rw [hh] at hi
  change ‖(EuclideanSpace.single 0 1 : Space 0)-0‖^2 ≤
    ε*‖(EuclideanSpace.single 0 1 : Space 0)-0‖^2 at hi
  simp at hi
  linarith

lemma repeatGuarantee (hg : guarantee κ L ε h false) (he : 0 < ε) (k : ℕ) :
    ∃ H : Fin (k*n) → ℝ, guarantee κ L (ε^k) H false := by
  induction k with
  | zero =>
    rw [zero_mul,pow_zero]
    exact ⟨fun _ => 0,fun u => ⟨0,fun _ => rfl, by rw [one_mul]; exact le_rfl⟩⟩
  | succ k ih =>
    obtain ⟨H,hH⟩ := ih
    rw [Nat.succ_mul]
    refine ⟨Fin.append H h,?_⟩
    intro u
    let z := iterate H u.g u.x (k*n)
    let v : Trial L (L/κ) := {u with x := z}
    obtain ⟨i,hi,hi'⟩ := hH u
    obtain ⟨j,hj,hj'⟩ := hg v
    rw [hi rfl] at hi'
    rw [hj rfl] at hj'
    have hh : iterate (Fin.append H h) u.g u.x (k*n+n) = iterate h u.g z n := by
      have hf (i : Fin (k*n)) : Fin.append H h (Fin.castLE (Nat.le_add_right _ _) i) = H i :=
        Fin.append_left _ _ i
      unfold z iterate
      rw [List.take_of_length_le (by simp), List.take_of_length_le (by simp),List.take_of_length_le (by simp),
        List.ofFn_add]
      simp only [hf,Fin.append_right,List.foldl_append]
    refine ⟨Fin.last _,fun _ => rfl,?_⟩
    rw [distSq,Fin.val_last,hh,pow_succ' ε k,mul_assoc]
    exact hj'.trans (mul_le_mul_of_nonneg_left hi' he.le)

end
end Manuscript
