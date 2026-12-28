-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section7.PieceError

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace SeqFive
variable {D : Data} {y A : ℝ} {a : Five} {i : ℕ}

lemma initAbs (h : fine D y A a) (v : Fin 5) : 0 < |a.init D y v| :=
  abs_pos.mpr (right_ne_zero_of_mul (initialSign (le_trans (by norm_num) h.1.2.2.1) h.1.1 v).ne')

lemma initExp (h : fine D y A a) (hl : Λ D y = y^8) (v : Fin 5) :
    |a.init D y v| ≤ exp (K A*y^(-8:ℤ))*D.b a.u.j*exp (-theta D y a.u v) := by
  have hj := (exp_pos _).trans (mem_filter.mp h.1.1.1.1.2.1).2
  rw [← log_le_log_iff (initAbs h v) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) hj.ne',log_exp,log_exp]
  linarith [logBound h hl v]

end SeqFive

end
end Manuscript
