-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.FourLog

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Four
open Join
variable {D : Data} {y B M s t ζ : ℝ} {i j k l w : ℕ}
variable {x g : ℕ → Plane} {a b : Line}

lemma gain
    (h : zone D y) (ho : ordinaryInput D y k j) (hx : planar D y k j x g)
    (ha : valid a D y k j 0 s) (hb : valid b D y k j (ζ₀ y (Λ D y)) s) (ht : 0 < t) (ht' : t ≤ eps D y) :
    tau D y 2800 (1/14) k j - 1000000000/Λ D y ≤ (block D y j x g a b t).gain k j := by
  obtain ⟨hy,_,hp,hl,_⟩ := scale h
  have hy' := zero_lt_one.trans_le hy
  have hl' := zero_lt_one.trans_le hl
  have hj := zero_lt_one.trans (sizes h ho).2.2.1
  have hS := posSum D k j
  obtain ⟨hu,hv⟩ := extremes h ho hx ha hb ht ht'
  have ha' := (startBounds h ho hx ha hb ht ht').1
  have hb' := logEnd h ho x g a b t
  have hm : 2800/Λ D y + 1/Λ D y ≤ 1000000000/Λ D y := by
    rw [← add_div];exact div_le_div_of_nonneg_right (by norm_num) hl'.le
  rw [tau,Block.gain,log_div hj.ne' (by positivity),log_div hv.ne' hu.ne']
  split_ifs with he
  · linarith only [ha',hb',hm,save h.2.1,Arc.logDecrease hy' hl ho.1 he.1 he.2]
  obtain ⟨hr,hr'⟩ := Arc.peakRange D ho.1
  have hc : log (P D y/6+peak D k j) ≤ log (sumPos D k j+P D y/6) :=
    log_le_log (by positivity) (by linarith)
  rw [neg_div]
  linarith only [ha',hb',hm,hc]

/-- The witnesses used to define ℒ in Appendix A.3, before the estimates of Lemma A.4. -/
def built (D : Data) (y : ℝ) (k j : ℕ) (c : Block) :=
  ∃ x g a b s t, planar D y k j x g ∧ valid a D y k j 0 s ∧
    valid b D y k j (ζ₀ y (Λ D y)) s ∧ 0 < t ∧ t ≤ eps D y ∧ c = block D y j x g a b t

lemma makeBlock (hd : D.std B M) (hm : 16 ≤ M) (hh : y < log D.H)
    (h : zone D y) (k j : ℕ) (ho : ordinaryInput D y k j) :
    ∃ c, ordinary D y 2800 (1/14) 1000000000 k j c ∧ built D y k j c := by
  have hs : ¬long D y (Ioo k j) := by
    intro he
    apply ho.2.2.1
    exact lt_of_lt_of_le he (sum_le_sum_of_subset_of_nonneg
      (fun _ hi => mem_Ioc.mpr ⟨(mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2.le⟩)
      (fun _ _ _ => abs_nonneg _))
  obtain ⟨x,g,hx⟩ := Arc.arcData h.1 ho.1 hs
  change planar D y k j x g at hx
  obtain ⟨_,_,hj,hj',hz,hz'⟩ := sizes h ho
  obtain ⟨s,hr⟩ := Ramp.rampData hd (by linarith [h.2.1]) hh hm k j ho.1 ho.2.1 ho.2.2.2 hj'
  obtain ⟨xa,za,ga,qa,ha⟩ := hr 0 (by rw [abs_zero];linarith)
  obtain ⟨xb,zb,gb,qb,hb⟩ := hr (ζ₀ y (Λ D y)) (by rw [abs_of_pos hz];exact hz')
  let a : Line := ⟨xa,za,ga,qa⟩
  let b : Line := ⟨xb,zb,gb,qb⟩
  change valid a D y k j 0 s at ha
  change valid b D y k j (ζ₀ y (Λ D y)) s at hb
  obtain ⟨t,ht,ht',hturn⟩ := turnChoice h ho hx ha hb
  refine ⟨(block D y j x g a b t),⟨ok h ho hx ha hb ht ht',hturn,small h ho hx ha hb ht ht',
    gain h ho hx ha hb ht ht',fun _ c => compatible h ho hx ha hb ht c⟩,
    x,g,a,b,s,t,hx,ha,hb,ht,ht',rfl⟩

/-- Proposition 6.3 with the construction witnesses retained. -/
theorem constructed : uniform fun D y =>
    zone D y ∧ ∃ L : ℕ → ℕ → Block, ∀ k j, ordinaryInput D y k j →
      ordinary D y 2800 (1/14) 1000000000 k j (L k j) ∧ built D y k j (L k j) := by
  intro B hB
  obtain ⟨s,hs,m,hm,h⟩ := zones B hB
  refine ⟨s,hs,max 16 m,le_max_of_le_right hm,?_⟩
  intro D hd y hy hh
  have hz := h D (weakenStd hd (le_max_right _ _)) y hy hh
  let : Nonempty Block := ⟨tailBlock D 0⟩
  choose! L hL using makeBlock hd (le_max_left _ _) hh hz
  exact ⟨hz,L,hL⟩

theorem ordinaryBlocks : OrdinaryBlocks := by
  refine ⟨2800,by norm_num,1/14,by norm_num,1000000000,by norm_num,?_⟩
  intro B hB
  obtain ⟨s,hs,m,hm,hl⟩ := constructed B hB
  refine ⟨s,hs,m,hm,?_⟩
  intro D hd y hy hh k j hj
  obtain ⟨_,L,hL⟩ := hl D hd y hy hh
  exact ⟨_,(hL k j hj).1⟩

lemma firstOfBuilt {c : Block} (h : zone D y) (ho : ordinaryInput D y k j)
    (hc : built D y k j c) : firstBounds D y 1000000000 k j c := by
  obtain ⟨x,g,a,b,s,t,hx,ha,hb,ht,ht',rfl⟩ := hc
  refine ⟨fun _ hi => firstInners h ho hx ha hb ht ht' hi,
    (startBounds h ho hx ha hb ht ht').2,?_⟩
  exact fun _ hw hh => (lowerPlane h hx hw hh).trans (firstSize h ho hx ha hb ht ht').1

theorem fourBlock : FirstPoint := by
  refine ⟨2800,by norm_num,1/14,by norm_num,1000000000,by norm_num,?_⟩
  intro B hB
  obtain ⟨s,hs,m,hm,hl⟩ := constructed B hB
  refine ⟨s,hs,m,hm,?_⟩
  intro D hd y hy hh
  obtain ⟨hz,L,hL⟩ := hl D hd y hy hh
  exact ⟨L,fun k j hj => ⟨(hL k j hj).1,firstOfBuilt hz hj (hL k j hj).2⟩⟩

end Four
end
end Manuscript
