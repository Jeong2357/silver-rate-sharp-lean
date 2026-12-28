-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Compatible

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Glue
variable {D : Data} {k j l m i u : ℕ} {a b c : Block}

variable {d : ℕ} {T : Space a.dim →ₗᵢ[ℝ] Space d} {V : Space b.dim →ₗᵢ[ℝ] Space d} {t : ℝ}

def includesBlock (a b : Block) (k j : ℕ) :=
  ∃ t > (0:ℝ), ∃ T : Space b.dim →ₗᵢ[ℝ] Space a.dim,
    ∀ i ∈ Icc k j, a.x i = t • T (b.x i)

lemma includesSelf (a : Block) (k j : ℕ) : includesBlock a a k j :=
  ⟨1,one_pos,LinearIsometry.id,fun i _ => by simp⟩

lemma combine (ha : a.ok D k j) (hb : b.ok D j l) (hf : fits k j l a b) :
    ∃ w : Block, w.ok D k l ∧ includesBlock w b j l ∧
      (∀ c : Block, ∀ u v, v ≤ j → includesBlock a c u v → includesBlock w c u v) ∧
      (∀ c : Block, ∀ m, c.ok D l m → b.turn j l → fits j l m b c → fits k l m w c) := by
  obtain ⟨n,T,V,he,hi⟩ := rotate ha.2.2.2.1 hb.2.2.1
  let s := ‖a.x j‖/‖b.x j‖
  let p := copy a T 1
  let q := copy b V s
  have hs : 0 < s := div_pos (norm_pos_iff.mpr ha.2.2.2.1) (norm_pos_iff.mpr hb.2.2.1)
  have hj : p.x j = q.x j := by
    change (1:ℝ) • T (a.x j) = s • V (b.x j)
    exact (one_smul _ _).trans he
  have hp := copyOK ha one_pos T
  have hq := copyOK hb hs V
  refine ⟨combined p q j,spliceOK hp hq hj (crossCopy ha hb hf hi),
    ⟨s,hs,V,fun i h => xRight p q (mem_Icc.mp h).1⟩,?_,?_⟩
  · rintro c u v hv ⟨t,ht,U,hu⟩
    refine ⟨t,ht,T.comp U,?_⟩
    intro i h
    rw [xLeft hj ((mem_Icc.mp h).2.trans hv)]
    change (1:ℝ) • T (a.x i) = t • T (U (c.x i))
    rw [one_smul,hu i h,map_smul]
  intro c m hc ht hf'
  apply nextFits hp hq (scaledFits hf' V s) hc
  intro i
  have hu : ⟪b.x l,b.x j⟫_ℝ = 0 := by rw [real_inner_comm];exact ht
  simp only [copy,one_smul,real_inner_smul_right,hi,hu,mul_zero,zero_div,and_self]

lemma assemble (N : ℕ) (J : ℕ → ℕ) (B : ℕ → Block)
    (hb : ∀ i < N+1, (B i).ok D (J i) (J (i+1)))
    (ht : ∀ i, i+1 < N+1 → (B i).turn (J i) (J (i+1)) ∧
      fits (J i) (J (i+1)) (J (i+2)) (B i) (B (i+1))) :
    ∃ w : Block, w.ok D (J 0) (J (N+1)) ∧
      (∀ i < N+1, includesBlock w (B i) (J i) (J (i+1))) ∧
      (∀ c : Block, ∀ m, c.ok D (J (N+1)) m → (B N).turn (J N) (J (N+1)) →
        fits (J N) (J (N+1)) m (B N) c → fits (J 0) (J (N+1)) m w c) := by
  induction N with
  | zero =>
    refine ⟨B 0,hb 0 (by decide),?_,fun _ _ _ _ h => h⟩
    intro i hi
    rw [show i = 0 by omega]
    exact includesSelf _ _ _
  | succ N ih =>
    obtain ⟨a,ha,hp,hc⟩ := ih (fun i hi => hb i (by omega)) (fun i hi => ht i (by omega))
    have hg := hb (N+1) (by omega)
    obtain ⟨hr,hf⟩ := ht N (by omega)
    obtain ⟨w,hw,h₁,h₂,h₃⟩ := combine ha hg (hc _ _ hg hr hf)
    refine ⟨w,hw,?_,h₃⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi'|rfl
    · have hm : MonotoneOn J (Set.Iic (N+1)) := by
        apply monotoneOn_of_le_add_one (Set.ordConnected_Iic)
        intro i _ hj _
        exact (hb i (by change i ≤ N+1 at hj;omega)).1.le
      exact h₂ _ _ _ (hm (Nat.succ_le_of_lt hi') Set.self_mem_Iic (Nat.succ_le_of_lt hi')) (hp i hi')
    exact h₁

end Glue

end
end Manuscript
