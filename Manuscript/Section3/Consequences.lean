-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.StrongRate
import Manuscript.Section3.ConvexRate
import Manuscript.Section3.Corollary
import Manuscript.Section3.Anytime
import Manuscript.Section4.Conclusion

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

theorem stronglyConvex : StrongLowerBound := strongOfCount countByContradiction
theorem convex : ConvexLowerBound := convexOfStrong stronglyConvex
theorem lastIterate : LastIterateBounds := lastOfMain convex stronglyConvex
theorem anytime : AnytimeLowerBound := anytimeOfCount countByContradiction lastIterate

end
end Manuscript
