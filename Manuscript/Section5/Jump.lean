-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.CutsProof

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma jumpMerge {a b h u z c C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 < h)
    (hu : 0 < u) (hz : 0 < z) (hle : z ≤ h)
    (hs : ∀ a b η : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ η → η ≤ 1 → 0 < a+η → 0 < b+η →
      gamma*((a+b+1)^r-a^r-b^r)+c*dev a b-C*η^r ≤ log ((a+b+1+η)/((a+η)*(b+η)))) :
    localPotential z (a+b+h) u h - localPotential z b u h - localPotential z a h h ≤
      -c*h^r*dev (a/h) (b/h) + C*z^r := by
  have ha' := div_nonneg ha hh.le
  have hb' := div_nonneg hb hh.le
  have he := div_pos hz hh
  have ht := hs (a/h) (b/h) (z/h) ha' hb' he.le ((div_le_one hh).mpr hle)
    (add_pos_of_nonneg_of_pos ha' he) (add_pos_of_nonneg_of_pos hb' he)
  have heq : (a/h+b/h+1+z/h)/((a/h+z/h)*(b/h+z/h)) =
      ((a+b+h+z)/u) / ((b+z)/u) / ((a+z)/h) := by
    field_simp
    <;> ring
  rw [heq,log_div (by positivity) (by positivity),log_div (by positivity) (by positivity),
    show a/h+b/h+1=(a+b+h)/h by field_simp,
    div_rpow (by positivity) hh.le,div_rpow ha hh.le,div_rpow hb hh.le,div_rpow hz.le hh.le] at ht
  have hh' := rpow_pos_of_pos hh r
  field_simp at ht
  unfold localPotential
  linarith

lemma P_bounds {D : Data} {y : ℝ} (hy : 1 ≤ y) (hd : X y ≤ D.κ) :
    0 < P D y ∧ P D y ≤ X y := by
  have hx : 0 < X y := exp_pos _
  have hl : 1 ≤ Λ D y := le_min (one_le_pow₀ hy)
    (one_le_rpow ((one_le_div hx).mpr hd) (by norm_num))
  exact ⟨div_pos hx (zero_lt_one.trans_le hl),div_le_self hx.le hl⟩

theorem allJumps : ∃ c > 0, ∃ C > 0, ∀ (B M : ℝ) (D : Data), D.std B M →
    ∀ y ≥ (1:ℝ), y < log D.H → ∀ σ ≤ D.n, ∀ v ∈ Icc 1 σ, D.b v = X y →
    jump D v σ ≤ -c*(D.b v)^r*deviation D v+C*(P D y)^r := by
  obtain ⟨c,hc,C,hC,hs⟩ := sharp
  refine ⟨min c p,lt_min hc p_pos,max C p,lt_max_of_lt_left hC,?_⟩
  intro B M D hd y hy hyH σ hn v hv he
  have hH := hd.2.1
  have hk := hd.2.2.1
  have hx : X y ≤ D.κ := ((lt_log_iff_exp_lt hH).mp hyH).le.trans (by linarith)
  obtain ⟨hz,hz'⟩ := P_bounds hy hx
  have hp : 0 < D.b v := he.symm ▸ (show 0 < X y from exp_pos y)
  have hlog : log (D.b v) = y := by rw [he,X,log_exp]
  have hvn : v ∈ Icc 1 D.n := mem_Icc.mpr ⟨(mem_Icc.mp hv).1,(mem_Icc.mp hv).2.trans hn⟩
  have hr := (rpow_pos_of_pos hp r).le
  have hr' := (rpow_pos_of_pos hz r).le
  unfold jump
  dsimp only
  rw [hlog]
  split
  next hu =>
    have hu' := hu.trans hn
    rw [mergePos hvn hp,deviation,if_pos hu']
    refine le_trans (jumpMerge (posSum _ _ _) (posSum _ _ _) hp
        (hp.trans (next_val hu')) hz (hz'.trans_eq he.symm) hs) ?_
    have hdv := (devBounds D v).1
    rw [deviation,if_pos hu'] at hdv
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) hr) hdv)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hr')
  next =>
    have ht := oneInterval _ _ _ _ (posSum D (before D v) v) hp le_rfl hz
    have hm : min c p * deviation D v ≤ p := (mul_le_of_le_one_right
      (lt_min hc p_pos).le (devBounds D v).2).trans (min_le_right _ _)
    unfold localPotential
    linarith only [ht.1,ht.2,mul_le_mul_of_nonneg_right hm hr,
      mul_le_mul_of_nonneg_right (le_max_right C p) hr']

end
end Manuscript
