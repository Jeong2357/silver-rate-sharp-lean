-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Envelope

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Glue
variable {D : Data} {k j l m i u : ℕ} {a b c : Block}

def planes (b : Block) (k j : ℕ) (x : Space b.dim) :=
  (insert (0:ℝ) ((Ico k j).image fun i => ⟪b.g i,x⟫_ℝ-b.dual i)).max' (insert_nonempty _ _)

lemma planesLe {x : Space b.dim} {t : ℝ} :
    planes b k j x ≤ t ↔ 0 ≤ t ∧ ∀ i ∈ Ico k j, ⟪b.g i,x⟫_ℝ-b.dual i ≤ t := by
  rw [planes,max'_le_iff]
  simp only [Finset.forall_mem_insert,Finset.forall_mem_image]

lemma planesNonneg (b : Block) (k j : ℕ) (x : Space b.dim) : 0 ≤ planes b k j x :=
  (planesLe.mp (le_refl (planes b k j x))).1

lemma planesLower (b : Block) (hi : i ∈ Ico k j) (x : Space b.dim) :
    ⟪b.g i,x⟫_ℝ-b.dual i ≤ planes b k j x := (planesLe.mp (le_refl _)).2 i hi

lemma polyhedral (hb : b.ok D k j) : Moreau.admissible (planes b k j) := by
  refine ⟨⟨convex_univ,?_⟩,le_antisymm (planesLe.mpr ⟨le_rfl,?_⟩) (planesNonneg ..),planesNonneg b k j⟩
  · intro x _ y _ s t hs ht hst
    rw [smul_eq_mul,smul_eq_mul,planesLe]
    refine ⟨add_nonneg (mul_nonneg hs (planesNonneg ..)) (mul_nonneg ht (planesNonneg ..)),?_⟩
    intro i hi
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left (planesLower b hi x) hs,
      mul_le_mul_of_nonneg_left (planesLower b hi y) ht,congrArg (· * b.dual i) hst]
  intro i hi
  rw [inner_zero_right,zero_sub]
  exact neg_nonpos.mpr (hb.2.2.2.2 i hi).2.2.1

lemma contact (hb : b.ok D k j) (hi : i ∈ Ico k j) :
    planes b k j (b.z i) = b.q i ∧ Moreau.supports (planes b k j) (b.z i) (b.g i) := by
  have he : planes b k j (b.z i) = b.q i := by
    apply le_antisymm
    · apply planesLe.mpr
      refine ⟨(hb.2.2.2.2 i hi).2.1,fun u hu => ?_⟩
      linarith [(hb.2.2.2.2 u hu).2.2.2.2 i hi]
    have h := planesLower b hi (b.z i)
    rw [Block.dual] at h
    linarith
  refine ⟨he,fun x => ?_⟩
  rw [inner_sub_right,he]
  have h := planesLower b hi x
  rw [Block.dual] at h
  linarith

lemma bStep (D : Data) (i : Fin D.n) : D.b (i.val+1) = D.h i := by
  simp [Data.b]

lemma realization (hd : 1 ≤ D.κ) (hb : b.ok D 0 j) :
    ∃ v : Trial 1 (1/D.κ), v.o = 0 ∧ v.x ≠ 0 ∧
      ∃ T : Space b.dim →ₗᵢ[ℝ] Space v.d, ∀ i ≤ j, iterate D.h v.g v.x i = T (b.x i) := by
  let ha := polyhedral hb
  refine ⟨Moreau.trial ha hd (b.x 0),rfl,hb.2.2.1,LinearIsometry.id,?_⟩
  change ∀ i ≤ j, iterate D.h (Moreau.gradient D.κ ha) (b.x 0) i = b.x i
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have hv : i ∈ Ico 0 j := mem_Ico.mpr ⟨Nat.zero_le _,hi⟩
    let t : Fin D.n := ⟨i,hi.trans hb.2.1⟩
    obtain ⟨hx,_,_,he,_⟩ := hb.2.2.2.2 i hv
    rw [updateEq _ _ D.h _ _ t,ih (by omega),← bStep D t,Moreau.update ha hx (contact hb hv).2]
    exact he.symm

end Glue

end
end Manuscript
