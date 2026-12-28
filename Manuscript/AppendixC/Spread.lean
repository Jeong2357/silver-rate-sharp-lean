-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.Insert

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

def pieces (u : Split) (f : ℕ → ℕ → ℝ) : Row :=
  ![f u.k u.j,f u.k u.b+f u.b u.j,
    f u.k u.a+f u.a u.b+f u.b u.j,
    f u.k u.b+f u.b u.c+f u.c u.j,
    f u.k u.a+f u.a u.b+f u.b u.c+f u.c u.j]

set_option maxHeartbeats 2000000 in
lemma thetaPieces {u : Split} (h : u.pivots D y) :
    theta D y u = pieces u (term D y) := by
  obtain ⟨_,_,ha,hb,hc,hj,_⟩ := h
  have hak := ha.trans hb
  have hck := hak.trans hc
  have hjk := hck.trans hj
  have hca := hb.trans hc
  have hja := hca.trans hj
  have hjb := hc.trans hj
  ext v
  fin_cases v <;> simp [theta,subsets,pieces,term,prev,ha,hb,hc,hj,hak,hck,hjk,hca,hja,hjb,
    ha.ne,hb.ne,hc.ne,hj.ne,hca.ne,hja.ne',hjb.ne',hj.ne',ha.not_gt,hb.not_gt,hc.not_gt,
    hj.not_gt,hca.not_gt,hja.not_gt,hjb.not_gt,filter_insert,filter_singleton,sup_insert,
    max_eq_right hca.le,max_eq_right hb.le,max_eq_right hc.le,max_eq_right hak.le,max_eq_right hck.le,
    sup_eq_right.mpr ha.le,sup_eq_right.mpr hb.le,sup_eq_right.mpr hc.le,
    sup_eq_right.mpr hak.le,sup_eq_right.mpr hck.le] <;> ring

lemma deviationMean {u : Split} {f : ℕ → ℕ → ℝ} {d : ℝ} (he : 0 < d)
    (ha : |f u.k u.a+f u.a u.b-f u.k u.b| ≤ 15*d)
    (hb : |f u.k u.b+f u.b u.j-f u.k u.j| ≤ 15*d)
    (hc : |f u.b u.c+f u.c u.j-f u.b u.j| ≤ 15*d)
    (v : Fin 5) : |pieces u f v-mean (pieces u f)| ≤ 90*d := by
  have h (i : Fin 5) : |pieces u f i - f u.k u.j| ≤ 45*d := by
    rw [abs_le]
    fin_cases i <;> simp [pieces] <;> (try constructor) <;>
      linarith only [abs_le.mp ha,abs_le.mp hb,abs_le.mp hc,he]
  rw [betaMean,abs_le]
  constructor <;> linarith only [abs_le.mp (h v),abs_le.mp (h 0),abs_le.mp (h 1),
    abs_le.mp (h 2),abs_le.mp (h 3),abs_le.mp (h 4)]

lemma fluctuation (h : fine D y A a) (hl : Λ D y = y^8) :
    let w := theta D y a.u
    2*mean w-(90*d y)^3 ≤ log (mgf w)-log (mgf (-w)) := by
  obtain ⟨_,_,_,ha,ha',hb,hb',hc,hc'⟩ := h.1.2.1
  have hx : 0 < X y := exp_pos _
  have hj := hx.trans (mem_filter.mp h.1.1.1.1.2.1).2
  have hp : 0 < D.b a.u.b := by linarith [(pivotCost h.1 (i:=a.u.b) (by simp)).1]
  apply spread _ (by linarith [(errors h).2.1])
  rw [thetaPieces h.1.1.1.1]
  exact deviationMean (errors h).1
    (insertionCost h hl (by simp) ha ha' hp)
    (insertionCost h hl (by simp) hb hb' hj)
    (insertionCost h hl (by simp) hc hc' hj)

end SeqFive

end
end Manuscript
