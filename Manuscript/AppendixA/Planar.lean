-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section6.Envelope
import Manuscript.AppendixA.GlobalFlow

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

open Filter Topology MeasureTheory
variable {κ a b c d t : ℝ} {u v : ℝ → Plane} {i : Fin 2}

lemma compactK (hw : 1 < W) : IsCompact (K W) := by
  have hc : IsClosed (K W) := by
    unfold K
    have hc (i : Fin 2) : Continuous (fun z : Plane => z i) := by fun_prop
    have hm : Continuous (fun z : Plane => (max (z 0-alpha W) 0)^2+(z 1+alpha W)^2) := by fun_prop
    exact (isClosed_le continuous_const (hc 0)).inter
      ((isClosed_le continuous_const (hc 1)).inter (isClosed_le hm continuous_const))
  apply (isCompact_closedBall (0:Plane) (1+2*alpha W)).of_isClosed_subset hc
  intro z hz
  rw [Metric.mem_closedBall,dist_zero_right]
  exact normK hw hz

lemma zeroK (hw : 1 < W) : (0:Plane) ∈ K W :=
  down hw (tipMem hw) (fun i => ⟨le_rfl,nonneg (tipMem hw) i⟩)

lemma projExists (hw : 1 < W) (x : Plane) : ∃ g, proj W x g := by
  obtain ⟨g,hg,h⟩ := (compactK hw).exists_isMinOn ⟨0,zeroK hw⟩
    (f:=fun g => ‖x-g‖) (by fun_prop)
  exact ⟨g,hg,fun z hz => h hz⟩

def foot (W : ℝ) (x : Plane) := if h : 1 < W then (projExists h x).choose else 0

lemma footProj (hw : 1 < W) (x : Plane) : proj W x (foot W x) := by
  rw [foot,dif_pos hw];exact (projExists hw x).choose_spec

lemma footEq (hw : 1 < W) (h : proj W x g) : foot W x = g := by
  have hh := footProj hw x
  have h₁ := (supportIff h.1).mp h _ hh.1
  have h₂ := (supportIff hh.1).mp hh _ h.1
  have he : ‖foot W x-g‖^2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq,show foot W x-g = (x-g)-(x-foot W x) by abel]
    rw [inner_sub_right,inner_sub_left,inner_sub_left]
    simp only [inner_sub_right,inner_sub_left,real_inner_comm g x,
      real_inner_comm (foot W x) x,real_inner_comm (foot W x) g] at h₁ h₂ ⊢
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith))

def support (W : ℝ) (z : Plane) := sSup ((fun g => ⟪g,z⟫_ℝ) '' K W)

lemma supportsAll (hw : 1 < W) (hg : g ∈ K W) (z : Plane) : ⟪g,z⟫_ℝ ≤ support W z :=
  le_csSup ((compactK hw).image (show Continuous fun g => ⟪g,z⟫_ℝ by fun_prop)).bddAbove
    ⟨g,hg,rfl⟩

lemma supportAdm (hw : 1 < W) : Moreau.admissible (support W) := by
  have hp (z : Plane) : 0 ≤ support W z := by simpa using supportsAll hw (zeroK hw) z
  have h (z : Plane) : ((fun g => ⟪g,z⟫_ℝ) '' K W).Nonempty :=
    ⟨_,0,zeroK hw,rfl⟩
  refine ⟨⟨convex_univ,?_⟩,le_antisymm (csSup_le (h _) ?_) (hp _),hp⟩
  · intro x _ y _ a b ha hb _
    apply csSup_le (h _)
    rintro _ ⟨g,hg,rfl⟩
    dsimp only
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left (supportsAll hw hg x) ha)
      (mul_le_mul_of_nonneg_left (supportsAll hw hg y) hb)
  rintro _ ⟨g,_,rfl⟩
  simp

end Arc

end
end Manuscript
