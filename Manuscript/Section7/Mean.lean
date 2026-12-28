-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Core

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

lemma betaMean (x : Row) :
    mean x = (x 0+2*x 1+x 2+x 3+x 4)/6 := by
  simp only [mean,Fin.sum_univ_succ]
  change (1*x 0+(2*x 1+(1*x 2+(1*x 3+(1*x 4+0)))))/6 = _
  ring

set_option maxHeartbeats 2000000 in
theorem insertion (D : Data) (y : ℝ) (u : Split) (hu : u.valid D y) :
    theta D y u 2 - theta D y u 1 = theta D y u 4 - theta D y u 3 := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := hu.1
  have hak := ha.trans hb
  have hck := hak.trans hc
  have hjk := hck.trans hj
  have hca := hb.trans hc
  have hja := hca.trans hj
  have hjb := hc.trans hj
  have he1 : subsets u 1 = {u.b} := rfl
  have he2 : subsets u 2 = {u.a,u.b} := rfl
  have he3 : subsets u 3 = {u.b,u.c} := rfl
  have he4 : subsets u 4 = {u.a,u.b,u.c} := rfl
  simp only [theta,he1,he2,he3,he4]
  simp [prev, ha,hb,hc,hj,hak,hck,hjk,hca,hja,hjb,ha.ne,hb.ne,hc.ne,hj.ne,hca.ne,
    hja.ne',hjb.ne',hj.ne',ha.not_gt,hb.not_gt,hc.not_gt,hj.not_gt,hca.not_gt,hja.not_gt,
    hjb.not_gt,filter_insert,filter_singleton,sup_insert,max_eq_right hca.le,max_eq_right hb.le,max_eq_right hc.le,max_eq_right hak.le,max_eq_right hck.le,sup_eq_right.mpr ha.le,sup_eq_right.mpr hb.le,
    sup_eq_right.mpr hc.le,sup_eq_right.mpr hak.le,sup_eq_right.mpr hck.le]
  <;> ring

theorem meanIdentity : meanThree := by
  intro D y u hu
  rw [betaMean]
  linarith [insertion D y u hu]

theorem signCancellation (x : Row) (h1 : x 0 = x 1) (h2 : x 1 = x 2) (h3 : x 3 = x 4) :
    ∑ i, signs i * beta i * x i = 0 := by
  simp only [Fin.sum_univ_succ]
  change 1*1*x 0+(-1*2*x 1+(1*1*x 2+(1*1*x 3+(-1*1*x 4+0)))) = 0
  linarith

theorem signMiddle (x : Row) (h2 : x 1 = x 2) (h3 : x 3 = x 4) :
    ∑ i, signs i * beta i * x i = x 0 - x 1 := by
  simp only [Fin.sum_univ_succ]
  change 1*1*x 0+(-1*2*x 1+(1*1*x 2+(1*1*x 3+(-1*1*x 4+0)))) = _
  linarith

end
end Manuscript
