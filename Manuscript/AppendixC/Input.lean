-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixC.Entry

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

variable {u : Split} {v : ℕ} {C : ℝ}
lemma entryOrdinary (hy : 1000^50 ≤ y) (hc : 0 < C) (hC : (100000*C)^5 ≤ y)
    (hl : Λ D y = y^8) (hu : u.valid D y) (hs : u.shape D y 20) (hk : 0 < u.k)
    (hv : v ∈ Ioc u.k u.j) (ht : X y/rho^2 < D.b v) {b : Block} (ho : b.ok D u.k v)
    (hb : firstBounds D y C u.k v b) : entry D y (100+200*C) u.k v b := by
  obtain ⟨h₁,h₂⟩ := startRange hy hc hC hl hu hs hk hv ht hb
  have hp : 1 ≤ y := le_trans (by norm_num) hy
  have hy' := zero_lt_one.trans_le hp
  have hx : 0 < X y := exp_pos _
  have he : 40000*C ≤ y := by
    by_cases h : 1 ≤ 100000*C
    · linarith [(le_self_pow₀ h (by decide : (5:ℕ) ≠ 0))]
    linarith
  have ht' : C*X y^2/Λ D y^4 ≤ y^(-9:ℤ)*‖b.x u.k‖^2 := by
    rw [hl,← pow_mul,zpow_neg]
    norm_num
    rw [inv_mul_eq_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₃ : C*X y^2 ≤ y*‖b.x u.k‖^2 := by
      have hh := pow_le_pow_left₀ (by positivity : 0 ≤ X y/200) h₁ 2
      linarith only [mul_le_mul_of_nonneg_left hh hc.le,
        mul_le_mul_of_nonneg_right he (sq_nonneg ‖b.x u.k‖)]
    apply (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ y^9)).trans
    have h₄ := pow_le_pow_right₀ hp (by decide : (10:ℕ) ≤ 32)
    linarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg ‖b.x u.k‖)]
  intro i hi
  obtain ⟨⟨hg,hg'⟩,⟨hz,hz'⟩⟩ := hb.1 i hi
  refine ⟨⟨hg,hg'.trans ((le_div_iff₀ hx).mpr ?_)⟩,
    ⟨hz,hz'.trans (add_le_add (mul_le_mul_of_nonneg_right h₂ (ho.2.2.2.2 i hi).2.1) ht')⟩⟩
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hc.le (norm_nonneg (b.x u.k))),
    sq_nonneg ‖b.x u.k‖]

lemma entryFive (h : fine D y A a) (hc : 0 < C) (hk : 0 < a.u.k)
    (ho : (a.block D y).ok D a.u.k a.u.j) :
    entry D y (100+200*C) a.u.k a.u.j (a.block D y) := by
  intro i hi
  obtain ⟨⟨hg,hg'⟩,⟨hz,_⟩,he⟩ := edgeBounds h hi
  refine ⟨⟨hg,hg'.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)) (exp_pos _).le)⟩,hz,?_⟩
  have hp := zero_lt_one.trans_le (Geometry.small h.1.2.2.1).1
  exact (he hk).trans (le_add_of_nonneg_right (by positivity))

lemma blockSmall (h : fine D y A a) (hl : Λ D y = y^8) :
    (a.block D y).small D y a.u.k a.u.j := by
  have hy : 100 ≤ y := le_trans (by norm_num) h.1.2.2.1
  have hp : 100 ≤ Λ D y := hl.symm ▸ hy.trans (le_self_pow₀ (by linarith) (by decide))
  have h₁ : 100 ≤ Λ D y^6 := hp.trans (le_self_pow₀ (by linarith) (by decide))
  have h₂ : 100*Λ D y ≤ Λ D y^6 := by
    have hu := hp.trans (le_self_pow₀ (by linarith) (by decide : (5:ℕ) ≠ 0))
    linarith [mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ Λ D y)]
  intro i hi
  obtain ⟨⟨hg,hg'⟩,⟨hz,hz'⟩,_⟩ := edgeBounds h hi
  refine ⟨⟨hz,hz'.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))⟩,hg,hg'.trans ?_⟩
  have hx : 0 < X y := exp_pos _
  rw [Y,div_le_div_iff₀ hx (mul_pos hx (by linarith))]
  linarith only [mul_le_mul_of_nonneg_right h₂
    (mul_nonneg hx.le (sq_nonneg ‖(a.block D y).x a.u.k‖))]

end SeqFive

end
end Manuscript
