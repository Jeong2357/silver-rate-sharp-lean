-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.AppendixA.Tip

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Arc
variable {W : ℝ} {x g : Plane}

def offRay (W : ℝ) : Plane := WithLp.toLp 2
  ![2*(alpha W+sqrt (1+2*alpha W))+sqrt (1+2*alpha W),alpha W]

end Arc

end
end Manuscript
