-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section5.Removal

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

def piece (D : Data) (S : Finset ℕ) (y : ℝ) (j : ℕ) :=
  localPotential (P D y) (sumPos D (prev S j) j) (D.b j) (X y)
def pot (D : Data) (S : Finset ℕ) (y : ℝ) := ∑ j ∈ S, piece D S y j
def factor (D : Data) (S : Finset ℕ) (y : ℝ) :=
  ∑ j ∈ S, log ((sumPos D (prev S j) j + P D y)/D.b j)
def base (D : Data) (S : Finset ℕ) :=
  gamma*∑ j ∈ S, (sumPos D (prev S j) j)^r
def variablePart (D : Data) (S : Finset ℕ) (y : ℝ) := (X y)^r*factor D S y
lemma potEq (D : Data) (S : Finset ℕ) (y : ℝ) :
    pot D S y = base D S-variablePart D S y := by
  simp only [pot,piece,localPotential,sum_sub_distrib,base,variablePart,factor,mul_sum]

lemma jumpExact (hs : σ ≤ D.n) (h : state D σ v S) (hp : 0 < D.b v) :
    pot D (S.erase v) (log (D.b v))-pot D S (log (D.b v)) = jump D v σ := by
  let y := log (D.b v)
  have he : X y = D.b v := exp_log hp
  change pot D (S.erase v) y-pot D S y = _
  rw [pot,pot,← add_sum_erase S (piece D S y) h.1,
    show ∀ x y z : ℝ, x-(y+z) = x-z-y by intros;ring,← sum_sub_distrib]
  have h₁ (j : ℕ) (hj : j ∈ S.erase v) (hu : j ≠ afterCut D v) :
      piece D (S.erase v) y j-piece D S y j = 0 := by
    rw [piece,piece,otherPrev hs h hj hu,sub_self]
  unfold jump
  dsimp only
  split
  next hu =>
    rw [sum_eq_single_of_mem _ (afterMem hs h hu) h₁]
    simp only [piece,(changePrev hs h).1,(changePrev hs h).2,previous hs h,he]
    rfl
  next hu =>
    rw [sum_eq_zero (fun j hj => h₁ j hj (by
      have hi := (mem_Icc.mp ((h.2 _).mp (mem_erase.mp hj).2).1).2
      exact ne_of_lt (hi.trans_lt (not_le.mp hu)))),piece,previous hs h,he]

end Upper

end
end Manuscript
