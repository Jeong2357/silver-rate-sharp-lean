-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.LargeRate

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

variable {L m : ℝ} {n : ℕ}

def scaled (h : Fin n → ℝ) (L : ℝ) (i : Fin n) := h i*L

def scaleTrial (hL : 0 < L) (u : Trial 1 m) : Trial L (L*m) where
  d := u.d
  f x := L*u.f x
  g x := L • u.g x
  o := u.o
  x := u.x
  reg := by
    constructor
    · intro x
      apply hasGradientAt_iff_hasFDerivAt.mpr
      convert! (u.reg.1 x).hasFDerivAt.const_mul L using 1
      ext y
      change inner ℝ (L • u.g x) y = L * inner ℝ (u.g x) y
      rw [real_inner_smul_left]
    intro x y
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left (by simpa using u.reg.2 x y) hL.le
  cvx := by
    unfold strong
    convert! ConvexOn.smul hL.le u.cvx using 1
    ext x; rw [smul_eq_mul]; ring
  opt x := mul_le_mul_of_nonneg_left (u.opt x) hL.le

lemma iterScale (hL : 0 < L) (h : Fin n → ℝ) (u : Trial 1 m) (i : ℕ) :
    iterate h (scaleTrial hL u).g (scaleTrial hL u).x i =
    iterate (scaled h L) u.g u.x i := by
  have he : List.ofFn (scaled h L) = (List.ofFn h).map (· * L) := by
    rw [List.map_ofFn];rfl
  rw [iterate,iterate,he,← List.map_take,List.foldl_map]
  exact congrArg (fun f : Space u.d → ℝ → Space u.d => List.foldl f u.x ((List.ofFn h).take i))
    (show (fun y b => y - b • L • u.g y) = (fun y b => y - (b*L) • u.g y) by
      funext y b;rw [smul_smul])

lemma guaranteeScale {κ ε : ℝ} {v : Bool} (hL : 0 < L) (h : Fin n → ℝ)
    (hg : guarantee κ L ε h v) : guarantee κ 1 ε (scaled h L) v := by
  intro u
  have h' : ∀ t : Trial L (L*(1/κ)), ∃ i : Time n, (v = false → i.val = n) ∧
      distSq h t i.val ≤ ε * ‖t.x-t.o‖^2 := by
    rw [show L*(1/κ) = L/κ by ring]
    exact hg
  obtain ⟨i,hi,hi'⟩ := h' (scaleTrial hL u)
  rw [distSq,iterScale] at hi'
  exact ⟨i,hi,hi'⟩

lemma ratioScale (hL : 0 < L) (h : Fin n → ℝ) (u : Trial 1 m) (i : ℕ) :
    ratio h (scaleTrial hL u) i = ratio (scaled h L) u i := by
  rw [ratio,ratio,iterScale]
  simp only [scaleTrial,one_mul]
  rw [← mul_sub,mul_left_comm,mul_div_mul_left _ _ hL.ne']
  try rfl

lemma RScale (hL : 0 < L) (h : Fin n → ℝ) (v : Bool) :
    R 1 (scaled h L) v ≤ R L h v := by
  refine iSup_le fun u => iSup_le fun hu => ?_
  have h' : ∀ t : Trial L (L*0), t.x ≠ t.o →
      (if v then ⨅ i : Time n, ENNReal.ofReal (ratio h t i.val)
       else ENNReal.ofReal (ratio h t n)) ≤ R L h v := by
    rw [mul_zero]
    exact fun t ht => le_iSup_of_le t (le_iSup_of_le ht le_rfl)
  have hh := h' (scaleTrial hL u) hu
  simpa only [ratioScale] using hh

end
end Manuscript
