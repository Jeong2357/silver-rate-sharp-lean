-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Consequences

/-! # Numbered results in manuscript order -/
namespace Manuscript
noncomputable section
open Real Finset
open scoped Classical InnerProductSpace

/-- Theorem 1.1 (`thm:main`).
Let p = log₂(1+√2). There is an absolute c > 0 such that for L > 0, n ≥ 1 and h ∈ ℝⁿ, the
supremum of min_{0≤i≤n} 2(f(xᵢ)−f(x⋆))/(L‖x₀−x⋆‖²) is at least c n^(−p). The iterates are given
by (1.1). The supremum is over d ≥ 1, convex L-smooth f on ℝᵈ with a minimizer x⋆, and x₀ ≠ x⋆.

In Lean, p is `p`, xᵢ is `iterate`, the normalized error is `ratio`, and the supremum is `R L h
true` over `Trial L 0` with the stated restriction.

Proof. Apply the strongly convex bound (stronglyConvex) at half accuracy. Compare errors
(curvatureBounds) and invert the rate (convexOfStrong). -/
theorem theorem_1_1 :
  ∃ c > 0, ∀ L > 0, ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
  ENNReal.ofReal (c * (n:ℝ)^(-p)) ≤ R L h true := convex

/-- Theorem 1.2 (`thm:sc-complexity`).
For each κ₀ > 1 there is a c(κ₀) > 0 such that for κ ≥ κ₀, L > 0, 0 < ε ≤ 1/2 and n ≥ 1, any h ∈
ℝⁿ guaranteeing min_{0≤i≤n} ‖xᵢ−x⋆‖² ≤ ε‖x₀−x⋆‖² for every f ∈ 𝓕_{κ,L} and every x₀ satisfies n
≥ c(κ₀) κ^(1/p) log(1/ε).

In Lean, 𝓕_{κ,L} is represented by `Trial L (L/κ)`, the hypothesis by `guarantee κ L ε h true`,
c(κ₀) by `c` and 1/p by `r`.

Proof. Normalize (guaranteeScale), then separate (Reduction.randomIndex). Apply
countByContradiction and Kernel.quadraticAverage via countCost. Split the curvature range
(largeRate, smallRate) and combine (rateBeta). -/
theorem theorem_1_2 :
  ∀ κ₀ > 1, ∃ c > 0, (∀ κ ≥ κ₀, ∀ L > 0, ∀ ε > 0, ε ≤ 1/2 →
  ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ, guarantee κ L ε h true →
  c * κ^r * log (1/ε) ≤ (n:ℝ)) := stronglyConvex

/-- Corollary 1.3 (`cor:last`).
For L > 0, n ≥ 1 and h ∈ ℝⁿ, the supremum in Theorem 1.1 with the error at xₙ is at least c
n^(−p). For κ ≥ κ₀ > 1, L > 0 and 0 < ε < 1, if ‖xₙ−x⋆‖² ≤ ε‖x₀−x⋆‖² for every f ∈ 𝓕_{κ,L} and
every x₀, then n ≥ c(κ₀) κ^(1/p) log(1/ε) with the constant of Theorem 1.2.

In Lean, `R L h false` and `guarantee κ L ε h false` use xₙ. The two guarantees share `c` for
each κ₀, and `r` is 1/p.

Proof. Compare best and last errors (lastOfMain). Repeat the schedule (repeatGuarantee) until
Theorem 1.2 applies. Exclude an empty successful schedule (nonemptySchedule). -/
theorem corollary_1_3 :
  (∃ c > 0, ∀ L > 0, ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
    ENNReal.ofReal (c * (n:ℝ)^(-p)) ≤ R L h false) ∧
  ∀ κ₀ > 1, ∃ c > 0, (∀ κ ≥ κ₀, ∀ L > 0, ∀ ε > 0, ε ≤ 1/2 →
  ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ, guarantee κ L ε h true →
  c * κ^r * log (1/ε) ≤ (n:ℝ)) ∧ (∀ κ ≥ κ₀, ∀ L > 0, ∀ ε > 0, ε < 1 →
  ∀ n : ℕ, ∀ h : Fin n → ℝ, guarantee κ L ε h false →
  c * κ^r * log (1/ε) ≤ (n:ℝ)) := by
  refine ⟨lastIterate.1, ?_⟩
  intro κ₀ hk
  obtain ⟨c,hc,hb,hl⟩ := lastIterate.2 κ₀ hk
  refine ⟨c,hc,hb,?_⟩
  intro κ hκ L hL ε he hε n h hg
  exact hl κ hκ L hL ε he hε n (nonemptySchedule (hk.le.trans hκ) hL hε hg) h hg

/-- Theorem 1.4 (`thm:anytime`).
There is an absolute c > 0 such that for L > 0 and every real sequence h₁,h₂,…, infinitely many
n satisfy sup 2(f(xₙ)−f(x⋆))/(L‖x₀−x⋆‖²) ≥ c n^(−2p/(1+p)), with the supremum as in Theorem 1.1.

In Lean, hᵢ is `h (i−1)`, the supremum is `R` with `false` on the prefix of length n, and
`Set.Infinite` quantifies the lengths.

Proof. Test a quadratic (sumFloor) and the function with derivative min{x,1} (maxFloor).
Apply the count bound at record steps (recordCost), then argue by contradiction on late
prefixes (anytimeOfCount). -/
theorem theorem_1_4 :
  ∃ c > 0, ∀ L > 0, ∀ h : ℕ → ℝ, {n : ℕ | 1 ≤ n ∧
  ENNReal.ofReal (c * (n:ℝ)^(-(2*p/(1+p)))) ≤ R L (fun i : Fin n => h i.val) false}.Infinite := anytime

/-- Lemma 3.1 (`lem:random-index`).
Let κ ≥ 1, ε > 0 and h ∈ ℝⁿ. If min_{0≤i≤n} ‖xᵢ−x⋆‖² ≤ ε‖x₀−x⋆‖² for all f ∈ 𝓕_κ and x₀, there
is a random σ ∈ {0,…,n} with 𝔼‖x_σ−x⋆‖² ≤ ε‖x₀−x⋆‖² for all such f and x₀.

In Lean, `guarantee κ 1 ε h true` is the premise. `w` is the law of σ on `Time n` and `random κ
ε h w` is (3.2).

Proof. Prove convexity by orthogonal sums (Reduction.mixture). Apply the guarantee,
separate the error vectors (Reduction.separator) and handle x₀ = x⋆ (Reduction.randomIndex). -/
theorem lemma_3_1 :
  ∀ κ ≥ (1:ℝ), ∀ ε > 0, ∀ n : ℕ, ∀ h : Fin n → ℝ,
  guarantee κ 1 ε h true → ∃ w, random κ ε h w := Reduction.randomIndex

/-- Theorem 3.2 (`sc:thm:count`).
There is an absolute C > 0 such that for κ ≥ 1 and n ≥ κ^(1/p), if h ∈ ℝⁿ and σ ∈ {0,…,n}
satisfy (3.2) with ε = 1, then N(A) ≤ C n A^(−1/p) for 0 < A ≤ κ.

In Lean, `r` is 1/p, `random κ 1 h w` gives (3.2), and `N h w A` counts steps hᵢ ≥ A up to σ in
expectation under `w`.

Proof. Normalize a putative violation (normalization). Fix s using smallExponent, take a common
threshold (starExists), then contradict Upper.upper and jointLower. -/
theorem theorem_3_2 :
  ∃ C > 0, ∀ κ ≥ (1:ℝ), ∀ n : ℕ, κ^r ≤ (n:ℝ) →
  ∀ (h : Fin n → ℝ) (w : Time n → ℝ), random κ 1 h w →
  ∀ A : ℝ, 0 < A → A ≤ κ → N h w A ≤ C * (n:ℝ) * A^(-r) := countByContradiction

/-- Lemma 3.3 (`lem:average`).
Let κ ≥ 1, 0 < ε ≤ 1, and let h ∈ ℝⁿ and σ satisfy (3.2). For 1 ≤ A ≤ κ both ∫_{1/κ}^{1/A}
𝔼∑_{i≤σ}[log(1+λ|hᵢ|)+(log|1−λhᵢ|)⁻] dλ/λ and log(κ/A) log(1/ε) are at most (C/A)∫₀ᴬ N(u) du.

In Lean, `random κ ε h w` gives (3.2). λ is `t`, the negative part is `loss`, the expected sum
uses `prefixSum` and N(u) is `N h w u`.

Proof. Apply the quadratic test (Reduction.jensenChain). Integrate the stepwise bound
(Kernel.singleStep, layerCake, Kernel.averageBound). Infer the rate from this average
(Kernel.rateFromAverage). -/
theorem lemma_3_3 :
  ∃ C > 0, ∀ κ ≥ (1:ℝ), ∀ ε > 0, ε ≤ 1 → ∀ n : ℕ,
  ∀ (h : Fin n → ℝ) (w : Time n → ℝ), random κ ε h w →
  ∀ A : ℝ, 1 ≤ A → A ≤ κ →
    (∫ t in 1/κ..1/A, charge h w t / t) ≤ C/A * (∫ u in (0:ℝ)..A, N h w u) ∧
    log (κ/A)*log (1/ε) ≤ C/A * (∫ u in (0:ℝ)..A, N h w u) := Kernel.quadraticAverage

/-- Lemma 4.1 (`sc:lem:normalization`).
If Theorem 3.2 fails, there are schedules h of varying length n with random indices σ, κ > 1 and
H > 0 satisfying (3.2) at ε = 1. Write W = HʳN(H). Then H, κ/H, N(H) and W/n tend to infinity,
hᵢ ≠ κ, N(A) ≤ W A^(−r) for 0 < A ≤ H and 𝔼∑_{i≤σ}(log|1−hᵢ/κ|)⁻ ≤ C N(H)/log(κ/H).

In Lean, `D` stores `Data`, `D.mass` is W and `D.std B M` includes both bounds with constant
`B`. `M` is an arbitrary common lower bound, with W/n ≥ M expressed by `abundant D M`.

Proof. Maximize the weighted count (maxWeight). Integrate the envelope (integratedWeight),
choose curvature (chooseCurvature), and transfer the guarantee (decreaseK). -/
theorem lemma_4_1 :
  ¬(∃ C > 0, ∀ κ ≥ (1:ℝ), ∀ n : ℕ, κ^r ≤ (n:ℝ) →
  ∀ (h : Fin n → ℝ) (w : Time n → ℝ), random κ 1 h w →
  ∀ A : ℝ, 0 < A → A ≤ κ → N h w A ≤ C * (n:ℝ) * A^(-r)) → ∃ B > 0, ∀ M ≥ (1:ℝ), ∃ D : Data, D.std B M ∧ abundant D M := normalization

/-- Proposition 4.2 (`prop:joint-upper`).
For s sufficiently large and H sufficiently large depending on s, F(s)+r∫_s^{log H} F(y) dy ≤
−c(W+𝒟(s)).

In Lean, `joint D s` is the left side, `star t D.H` identifies t = t_* and `total D s t` is
W+𝒟(s). `abundant D M` gives W/n ≥ M.

Proof. Integrate the differential inequality between cuts (Upper.derivativePiece, Upper.flow).
Sum the jumps (allJumps, Upper.summed), bound the regularization error (Upper.payment), and
bound the endpoints (Upper.ends). -/
theorem proposition_4_2 :
  ∃ c > 0, ∃ s₀ ≥ (1:ℝ), ∀ s ≥ s₀, ∀ B > (0:ℝ),
  ∃ M ≥ (1:ℝ), ∀ D : Data, D.std B M → abundant D M → ∀ t,
  star t D.H → joint D s ≤ -c * total D s t := Upper.upper

/-- Proposition 4.3 (`prop:joint-lower`).
For s sufficiently large and H sufficiently large depending on s, F(s)+r∫_s^{log H} F(y) dy ≥ −C
s^(−c)(W+𝒟(s)).

In Lean, `highAt B` allows M to depend on s. `joint D s` is the left side and `total D s t` is
W+𝒟(s) at t = t_*.

Proof. Use lowerThreshold near the ends and lowerThree in the middle. Integrate the bound for
XʳM(y)/y (Few.few), then combine (Few.lowerFrom). -/
theorem proposition_4_3 :
  ∀ B > (0:ℝ), ∃ C > 0, ∃ c > (0:ℝ),
  highAt B (fun D s t => -(C*s^(-c)) * total D s t ≤ joint D s) := jointLower

/-- Lemma 5.1 (`lem:max-plus-excess`).
Let a,b ≥ 0, D = min{1,(a−ρ)²+(b−ρ)²}, 0 ≤ η ≤ 1 and a+η,b+η > 0. Then
log((a+b+1+η)/((a+η)(b+η))) ≥ γ((a+b+1)ʳ−aʳ−bʳ)+cD−Cηʳ.

In Lean, ρ, γ and D are `rho`, `gamma` and `dev a b`. The exponent r is `r`.

Proof. Establish the unshifted comparison (Sharp.unshifted), control the deviation after
shifting (deviationShift), then absorb the regularization error (sharp). -/
theorem lemma_5_1 :
  ∃ c > 0, ∃ C > 0, ∀ a b η : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ η →
  η ≤ 1 → 0 < a+η → 0 < b+η →
  gamma*((a+b+1)^r-a^r-b^r)+c*dev a b-C*η^r ≤ log ((a+b+1+η)/((a+η)*(b+η))) := sharp

/-- Proposition 6.1 (`prop:floor`).
For y < log H with y and H sufficiently large, F(y) ≥ −CW(1/y+ℰ(y)).

In Lean, `uniformAt B` states the range. `F D y`, `D.mass` and `errorTerm D y` are F(y), W and
ℰ(y).

Proof. Choose ordinary blocks (Four.ordinaryBlocks), apply Chain.assembleEstimate with no
replacements, and compare targets with F (Level.floorFrom). -/
theorem proposition_6_1 :
  ∀ B > 0, ∃ C > 0, uniformAt B fun D y =>
  -C*D.mass*(1/y+errorTerm D y) ≤ F D y := lowerThreshold

/-- Lemma 6.2 (`lem:gluing`).
Let m ≥ 1, 0 = j₀ < ⋯ < jₘ ≤ n and let 𝓑_l be a block on (j_{l−1},j_l]. For l < m assume that
its endpoints are orthogonal and that it is compatible with 𝓑_{l+1}. There exist f ∈ 𝓕_κ with
minimizer zero and x₀ ≠ 0 whose iterates from j_{l−1} to j_l are a scaled and rotated copy of
𝓑_l for each l.

In Lean, `b a` is 𝓑_{a+1}. `Block.ok`, `Block.turn` and `fits` give the hypotheses. `u` is the
instance, `iterate` gives xᵢ and `t` and `T` give the scale and linear isometry.

Proof. Rotate and rescale consecutive blocks (Glue.rotate). Splice by induction (Glue.assemble)
and realize the interpolation data (Glue.realization). -/
theorem lemma_6_2 :
  ∀ D : Data, 1 ≤ D.κ → ∀ (m : ℕ) (j : ℕ → ℕ) (b : ℕ → Block),
  1 ≤ m → j 0 = 0 → j m ≤ D.n → (∀ a < m, (b a).ok D (j a) (j (a+1))) →
  (∀ a, a+1 < m → (b a).turn (j a) (j (a+1)) ∧
    fits (j a) (j (a+1)) (j (a+2)) (b a) (b (a+1))) →
  ∃ u : Trial 1 (1/D.κ), u.o = 0 ∧ u.x ≠ 0 ∧ ∀ a < m, ∃ t > (0:ℝ),
    ∃ T : Space (b a).dim →ₗᵢ[ℝ] Space u.d, ∀ i ∈ Icc (j a) (j (a+1)),
      iterate D.h u.g u.x i = t • T ((b a).x i) := Glue.gluing

/-- Proposition 6.3 (`sc:lem:ordinary`).
There are absolute C₁,c₁ > 0 such that if 0 ≤ k < j ≤ n, (k,j] is not long and hⱼ > X/ρ², there
is a block ℒ with xₖ ⟂ xⱼ and Θ(ℒ) ≥ log(hⱼ/(S_I+P/6))−C₁/y−C/Λ for I = (k,j). It satisfies
(6.14)–(6.15) and is compatible with every following block satisfying them. If S_I ≤ 6X and
min{h_w,∑_{k<i<w} hᵢ⁻} > X y^(−1/5) for some w ∈ I, replace −C₁/y by c₁ y^(−1/5).

In Lean, `ordinaryInput` gives the interval hypotheses. ℒ is `b`, Θ is `Block.gain` and S_I is
`sumPos`. `ordinary` includes `Block.small`, `fits` and both alternatives via `tau` and
`negEvent`.

Proof. Construct the plane and ramp trajectories (Arc.arcData, Ramp.rampData). Combine the
coordinates (Four.makeBlock), verify the bound on Θ and compatibility (Four.gain,
Four.compatible), then select the family (Four.constructed). -/
theorem proposition_6_3 :
  ∃ C₁ > 0, ∃ c₁ > 0, ∃ C > 0, uniform fun D y =>
  ∀ k j, ordinaryInput D y k j → ∃ b, ordinary D y C₁ c₁ C k j b := Four.ordinaryBlocks

/-- Lemma 6.4 (`lem:exceptional`).
For each value of σ let J₁,…,Jₘ be disjoint long intervals in (0,σ]. Then 𝔼(m log Λ + μ((0,σ]))
≤ CW X^(−r) ℰ(y).

In Lean, `σfamily i` represents the J_l at σ = i. `long` and `Disjoint` give the hypotheses.
`D.avg`, `mu`, `D.mass` and `errorTerm` represent 𝔼, μ, W and ℰ.

Proof. Sum over the disjoint long intervals (familyEstimate), estimate the intermediate and
large steps (midBounds, topBudget), and absorb the errors (paidError). -/
theorem lemma_6_4 :
  ∀ B > 0, ∃ C > 0, uniformAt B fun D y =>
  ∀ σfamily : ℕ → Finset (ℕ × ℕ),
    (∀ i ≤ D.n, ∀ a ∈ σfamily i, a.1 < a.2 ∧ a.2 ≤ i ∧ long D y (Ioc a.1 a.2)) →
    (∀ i ≤ D.n, ∀ a ∈ σfamily i, ∀ b ∈ σfamily i, a ≠ b →
      Disjoint (Ioc a.1 a.2) (Ioc b.1 b.2)) →
    D.avg (fun i => (σfamily i).card * log (Λ D y) + mu D y (Ioc 0 i)) ≤
      C*D.mass*(X y)^(-r)*errorTerm D y := exceptional

/-- Proposition 6.5 (`sc:prop:working-realization`).
Let T satisfy (6.20) and T′ ⊆ T. For j ∈ T′ let j′,j″ be the next two elements of T and 𝓑ⱼ a
block on (kⱼ,j] with orthogonal endpoints satisfying (6.14)–(6.15). None of (kⱼ,j], (j,j′],
(j′,j″] is long, and kⱼ = 0 or h_{kⱼ} ≤ Y. Assume compatibility with ℒ_{j′} and, if j′ ∈ T′,
with 𝓑_{j′}. Assume Θ(𝓑ⱼ) ≤ τⱼ+C with C absolute. Then 𝔼[∑_{j∈T′,j≤σ} Θ(𝓑ⱼ)+∑_{j∈T∖T′,j≤σ} τⱼ] ≤
CW X^(−r) ℰ(y).

In Lean, `assembly` collects these conditions. T′ is `E`, kⱼ is `prev T j`, ℒ and 𝓑 are `L` and
`b`, Θ and τⱼ are `Block.gain` and `tau`. `A` is the constant in (c), `K` the resulting bound
and `D.avg` the expectation.

Proof. Fix the blocks ℒ (Four.ordinaryBlocks) and choose the blocks of Lemma B.1
(Join.badBlock), realize the selected chains (Chain.simultaneous), then apply the bounds on the
exceptional terms and the expectation (rareEstimate, Chain.avgCost). -/
theorem proposition_6_5 :
  ∃ C₁ > 0, ∃ c₁ > 0, ∃ C > 0, ∀ A > 0, ∀ B > 0, ∃ K > 0, uniformAt B fun D y =>
  ∃ L : ℕ → ℕ → Block, (∀ k j, ordinaryInput D y k j → ordinary D y C₁ c₁ C k j (L k j)) ∧
  ∀ T E b, assembly D y C₁ c₁ A T E L b →
  D.avg (fun i => ∑ j ∈ T.filter (· ≤ i), if j ∈ E then (b j).gain (prev T j) j
    else tau D y C₁ c₁ (prev T j) j) ≤ K*D.mass*(X y)^(-r)*errorTerm D y := by
  obtain ⟨C₁,h₁,c₁,h₂,C,hC,hL⟩ := Four.ordinaryBlocks
  refine ⟨_,h₁,_,h₂,_,hC,?_⟩
  intro A hA B hB
  obtain ⟨K,hK,s,hs,m,hm,h⟩ := Chain.assembleEstimate C₁ c₁ C A h₁ h₂ hC hA B hB
  obtain ⟨s',_,m',_,h'⟩ := hL B hB
  refine ⟨K,hK,max s s',hs.trans (le_max_left ..),max m m',hm.trans (le_max_left ..),?_⟩
  intro D hd y hy hh
  let : Nonempty Block := ⟨tailBlock D 0⟩
  choose! L hOrd using h' D (weakenStd hd (le_max_right ..)) y (max_le_iff.mp hy).2 hh
  exact ⟨L,hOrd,h D (weakenStd hd (le_max_left ..)) y (max_le_iff.mp hy).1 hh L hOrd⟩

/-- Lemma 7.1 (`lem:structure`).
Let j be a cut satisfying (G2) and (G3), with I = (k,j). Then S_I ≤ 6X. There are v₁ < v₂ < v₃
in I such that precisely v₂ exceeds X/ρ in step size and precisely v₁,v₂,v₃ exceed X/ρ². Set v₀
= k and v₄ = j. Up to factors 1+O(y^(−2/5)), h_{v₁} = h_{v₃} = h_{v₂}/ρ, and on each
(v_{i−1},vᵢ) the positive sum is h_{v₂} and the largest step is h_{v₂}/ρ². Exactly I_{v₁} =
(k,v₂), I_{v₂} = I and I_{v₃} = (v₂,j).

In Lean, `cuts`, `prev` and `sumPos` give j, k and S_I. `G2` and `G3` are the tests. `u.a`,
`u.b` and `u.c` in `Split` are v₁,v₂,v₃. `Split.pivots` gives the two sets and `Split.shape`
gives the estimates and neighbors.

Proof. Apply regularIntervals at the largest step in I and the largest step on each side
(Geometry.firstPeak), then combine the size and neighbor tests (Geometry.structureData). -/
theorem lemma_7_1 :
  ∃ C > 0, central fun D y =>
  ∀ j ∈ cuts D y, ∀ k, k = prev (cuts D y) j → G2 D y k j → G3 D y k j →
  sumPos D k j ≤ 6*X y ∧ ∃ u : Split, u.j = j ∧ u.pivots D y ∧ u.shape D y C := Geometry.structureLemma

/-- Lemma 7.2 (`lem:scalar`).
For v ∈ {v₁,v₂,v₃,j}, take η = P if v = j and η = 0 otherwise. There are ξₖ,…,ξ_{v−1} > 0 with
ξ_{v−1} = 1+η, ξᵢ = ξ_{i−1}−hᵢ f′(ξ_{i−1}) for k < i < v and S_{(u,v)}−CδX ≤ ξᵤ ≤ S_{(u,v)}+CP
for k ≤ u < v.

In Lean, `Split.valid` gives the interval and v₁,v₂,v₃. `scalar` states the conditions on `ξ`
using `slope` for f′, `sumPos` for S and `δ` for δ.

Proof. Take largest roots (Back.rootLarge). Bound partial sums with the signed integral
(signedStep), then propagate both estimates (Back.scalarRun). -/
theorem lemma_7_2 :
  ∃ C > 0, central fun D y => ∀ u : Split, u.valid D y →
  ∀ v ∈ ({u.a,u.b,u.c,u.j} : Finset ℕ), ∃ ξ, scalar D y C u v ξ := Back.scalarLemma

/-- Lemma 7.3 (`lem:gain`).
For j ∈ 𝒢(y), log(‖xⱼ‖/‖xₖ‖) ≥ θ(j)−C y^(−6/5).

In Lean, `forFive` quantifies the data for `good D y j`. `Block.gain` on `Five.block` is the
logarithm and `mean (theta D y a.u)` is θ(j).

Proof. Write the products (SeqFive.initExp). Expand the norms (SeqFive.normLogs) and absorb the
fluctuations (SeqFive.fluctuation). -/
theorem lemma_7_3 :
  ∀ A > 0, ∃ C > 0, forFive (fun D y a =>
  mean (theta D y a.u) - C*y^((-6:ℝ)/5) ≤ (a.block D y).gain a.u.k a.u.j) A := SeqFive.fiveGain

/-- Proposition 7.4 (`prop:five-block`).
For j ∈ 𝒢(y) there exist qᵤ such that xᵤ and (zᵤ,gᵤ,qᵤ) form a block 𝓑ⱼ on (k,j] satisfying
(6.14)–(6.15). If the next cut j′ belongs to 𝒢(y), then 𝓑ⱼ is compatible with 𝓑_{j′} and with
the blocks of Proposition 6.3 on (j,v] for j < v ≤ j′ and hᵥ > X/ρ².

In Lean, `Five.block` supplies 𝓑ⱼ and its `Block.q`. `Block.ok` and `Block.small` express the
conditions. `l` is j′, `good` means membership in 𝒢(y), `L` selects ℒ and `fits` gives
compatibility.

Proof. Use the directions for interpolation (SeqFive.formsBlock) and the endpoint bounds
(SeqFive.blockSmall). Use Four.fourBlock for the following block ℒ. Check the hypotheses of
Lemma C.2 in both cases (SeqFive.entryFive, SeqFive.entryOrdinary) and apply SeqFive.matching.
-/
theorem proposition_7_4 :
  ∀ A > 0, ∃ C₁ > 0, ∃ c₁ > 0, ∃ C > 0, central fun D y =>
  ∃ L : ℕ → ℕ → Block, (∀ k j, ordinaryInput D y k j → ordinary D y C₁ c₁ C k j (L k j)) ∧
  ∀ a : Five, a.valid D y A →
  let b := a.block D y
  let j := a.u.j
  let k := a.u.k
  let l := nxt (cuts D y) D.n j
  b.ok D k j ∧ b.small D y k j ∧ (good D y l →
    (∀ a' : Five, a'.valid D y A → a'.u.j = l → fits k j l b (a'.block D y)) ∧
    ∀ v ∈ Ioc j l, X y/rho^2 < D.b v → fits k j v b (L j v)) := by
  intro A hA
  obtain ⟨C₁,h₁,c₁,h₂,C,hC,hL⟩ := Four.fourBlock
  refine ⟨_,h₁,_,h₂,_,hC,?_⟩
  intro B hB
  obtain ⟨s,hs,m,hm,h⟩ := Level.both (centralFromUniform (hL B hB))
    (SeqFive.fiveBlock A hA C hC B hB)
  refine ⟨s,hs,m,hm,?_⟩
  intro D hd t ht y hy
  obtain ⟨⟨L,hord⟩,hb⟩ := h D hd t ht y hy
  refine ⟨L,fun k j hj => (hord k j hj).1,?_⟩
  intro a ha
  obtain ⟨ho,hs',hn⟩ := hb a ha
  refine ⟨ho,hs',?_⟩
  intro hnext
  refine ⟨(hn hnext).1,?_⟩
  intro v hv hx
  have hj := ha.1.2.1
  have hprev := prevNxt hj (mem_Icc.mp (mem_filter.mp hj).1).2
  have hshort := hnext.2.1.1.1
  rw [hprev] at hshort
  have hv' := mem_Ioc.mp hv
  have hdata := hord a.u.j v ⟨hv'.1,hv'.2.trans (mem_Icc.mp (mem_filter.mp hnext.1).1).2,
    Level.subShort hshort le_rfl hv'.2,hx⟩
  exact (hn hnext).2 v hv hx _ hdata.1.1 hdata.2

/-- Lemma 7.5 (`lem:remaining`).
For ℓ ∈ {0,1,2}, 𝔼 #{v ∈ T_ℓ ∖ T′ : v ≤ σ} ≤ C(1+M(y)+M₀(y)).

In Lean, `ecount` gives the expected count. `partitionCuts` is T_ℓ, `better` is T′, `missed` is
M(y) and `missedNeg` is M₀(y).

Proof. Examine consecutive cuts in 𝒢(y) and their endpoints (Runs.between), count the cuts
outside T′ (Runs.freeCount), then sum over the partition (Runs.partCount). -/
theorem lemma_7_5 :
  ∃ C > 0, central fun D y => ∀ l : ℕ, l ≤ 2 →
  ecount D (partitionCuts D y l \ better D y) ≤ C*(1+missed D y+missedNeg D y) := Runs.remaining

/-- Proposition 7.6 (`prop:three`).
For s sufficiently large and s ≤ y ≤ t_*, F(y)/6 + F(y−log ρ) + (4/3)F(y−2 log ρ) ≥
−(CXʳ/y)M(y)−CWℰ(y).

In Lean, `centralAt B` expresses the range up to t_*. `three D y` is the left side. `X y`,
`missed D y`, `D.mass` and `errorTerm D y` represent X, M(y), W and ℰ(y).

Proof. Apply Proposition 6.5 at each level (Level.levelEstimate, oneThreshold). Combine the
three logarithmic sums by the partition identity (meanIdentity, Level.threeFrom). -/
theorem proposition_7_6 :
  ∀ B > 0, ∃ C > 0, centralAt B fun D y =>
  -(C*X y^r/y)*missed D y-C*D.mass*errorTerm D y ≤ three D y := lowerThree

/-- Lemma 7.7 (`lem:few`).
For s sufficiently large and H sufficiently large depending on s, ∫_s^{t_*} Xʳ M(y) dy/y ≤ C
s^(−c)(W+𝒟(s)).

In Lean, `highAt B` gives this order of quantifiers and t = t_*. `missed D y` is M(y) and `total
D s t` is W+𝒟(s).

Proof. Separate failures (Few.priceBound), integrate the near and exceptional contributions
(Few.nearBound, Few.rareInt), then sum using the window bound (unitMass, Few.few). -/
theorem lemma_7_7 :
  ∀ B > 0, ∃ C > 0, ∃ c > (0:ℝ), highAt B fun D s t =>
  (∫ y in s..t, X y^r*missed D y/y) ≤ C*s^(-c)*total D s t := Few.few

/-- Lemma A.1 (`lem:arc-small`).
Let xₖ,…,x_{j−1} ∈ (0,∞)² satisfy x_{j−1} = (1/Y,1) and xᵢ = x_{i−1}−hᵢ∇f(x_{i−1}) for k < i <
j. Then ‖xᵢ‖ ≤ √Y whenever Π_K(xᵢ) ≠ ḡ.

In Lean, `planeRun` uses `planeGrad` for ∇f and `proj` for gᵢ = Π_K(xᵢ). `tip (Y D y)` is ḡ.

Proof. Follow the global trajectory (Arc.fullFlow). Differentiate the locally Lipschitz slope
almost everywhere (Arc.footAE, Arc.slopeAE) and integrate (Arc.slopeAnti). Compare tangent lines
and exclude escape (Arc.onCurveBound, Arc.runBound). -/
theorem lemma_A_1 :
  uniform fun D y => ∀ k j, k < j → j ≤ D.n →
  ∀ x g, planeRun D y k j x g → ∀ i ∈ Ico k j, g i ≠ tip (Y D y) → ‖x i‖ ≤ sqrt (Y D y) := Arc.arcSmall

/-- Lemma A.2 (`sc:lem:arc`).
If I = (k,j) is not long, there is a positive planar trajectory ending at (1/Y,1) at j−1 and
satisfying (A.5). For k ≤ i < j, put gᵢ = Π_K(xᵢ), zᵢ = xᵢ−gᵢ. Then zᵢ ≥ 0, ‖zᵢ‖ ≤ ⟨gᵢ,zᵢ⟩, ‖xᵢ‖
≤ CY, (xᵢ)₂ ≤ C√Y and ‖xₖ‖ ≤ (1+C/y+C/Λ)(√Y+P/Λ+max_{k≤u<j} ∑_{k<i≤u} hᵢ).

In Lean, `long` tests I. `planeRun` encodes x and g, `x i 1` is (xᵢ)₂ and `peak D k j` is the
maximum partial sum.

Proof. Construct the backward trajectory (Arc.construct), apply the pointwise bound of Lemma A.1
(Arc.runBound) and control the product (Arc.product). Bound the peak and collect estimates
(Arc.arcData). -/
theorem lemma_A_2 :
  ∃ C > 0, uniform fun D y => ∀ k j, k < j → j ≤ D.n →
  ¬long D y (Ioo k j) →
  ∃ x g, planeRun D y k j x g ∧
  (∀ i ∈ Ico k j, (∀ a, 0 ≤ x i a-g i a) ∧ ‖x i-g i‖ ≤ ⟪g i,x i-g i⟫_ℝ ∧
    ‖x i‖ ≤ C*Y D y ∧ x i 1 ≤ C*sqrt (Y D y)) ∧
  ‖x k‖ ≤ (1+C/y+C/Λ D y)*(sqrt (Y D y)+P D y/Λ D y+peak D k j) := Arc.arcTrajectory

/-- Lemma A.3 (`sc:lem:ramp`).
Let 0 ≤ k < j ≤ n, X/ρ² < hⱼ ≤ Y, |ζ| ≤ hⱼ/4 and μ = μ((k,j]). There are real xₖ,…,xⱼ ending at
ζ and triples (zᵢ,gᵢ,qᵢ) satisfying xᵢ = zᵢ+gᵢ and (6.8)–(6.9). For k ≤ i < j, c hⱼ exp(−μ) ≤
|xᵢ| ≤ CY exp(μ), |gᵢ| ≤ 1 and min{qᵢ,qᵢ*} ≥ c hⱼ² exp(−2μ)/Y. The sign of xₖ is independent of
ζ. If hᵢ < κ for k < i ≤ j, then xᵢ,zᵢ,gᵢ ≥ 0 for k ≤ i < j.

In Lean, `D.b` gives h, `m` is `mu D y (Ioc k j)`, `s` is the sign chosen before `ζ` and `g i*z
i-q i` is qᵢ*.

Proof. Use the piecewise potential (Ramp.priced, Ramp.rampSupport). Run the signed recursion
backwards (Ramp.runBounds). Bound the magnitudes and the lower bounds on qᵢ and qᵢ* (Ramp.size,
Ramp.lower) and fix the sign independently of the endpoint (Ramp.rampData). -/
theorem lemma_A_3 :
  ∃ c > 0, ∃ C > 0, uniform fun D y => ∀ k j, k < j → j ≤ D.n →
  X y/rho^2 < D.b j → D.b j ≤ Y D y →
  ∃ s : ℝ, ∀ ζ : ℝ, |ζ| ≤ D.b j/4 → ∃ x z g q : ℕ → ℝ,
  let m := mu D y (Ioc k j)
  x j = ζ ∧ (if 0 < x k then (1:ℝ) else if x k < 0 then -1 else 0) = s ∧
  ∀ i ∈ Ico k j, x i = z i+g i ∧
    x (i+1) = (1-D.b (i+1))*g i+(1-D.b (i+1)/D.κ)*z i ∧
    (∀ l ∈ Ico k j, g i*z l ≤ g i*z i-q i+q l) ∧
    c*D.b j*exp (-m) ≤ |x i| ∧ |x i| ≤ C*Y D y*exp m ∧ |g i| ≤ 1 ∧
    c*(D.b j)^2*exp (-2*m)/Y D y ≤ min (q i) (g i*z i-q i) ∧
    ((∀ l ∈ Ioc k j, D.b l < D.κ) → 0 ≤ x i ∧ 0 ≤ z i ∧ 0 ≤ g i) := Ramp.ramp

/-- Lemma A.4 (`lem:first-point`).
For ℒ of Proposition 6.3 on (k,j], let b = xₖ and I = (k,j). For its triples (z,g,q), 0 ≤ ⟨g,b⟩
≤ C‖b‖ and 0 ≤ ⟨z,b⟩ ≤ ‖b‖q+CX²Λ^(−4). Also ‖b‖ ≤ (1+C/y+C/Λ)(S_I+P/6) and ‖b‖ ≥ h_w−C∑_{k<i<w}
hᵢ⁻ whenever w ∈ I and h_w > 1.

In Lean, `L k j` is ℒ with `ordinary` and `firstBounds` for the same block. `sumPos` gives S_I
and `sumNeg` the sum of negative parts.

Proof. Retain the witnesses from Four.constructed. Estimate the inner products
(Four.firstInners) and norm (Four.startBounds, Four.lowerPlane), then combine
(Four.firstOfBuilt). -/
theorem lemma_A_4 :
  ∃ C₁ > 0, ∃ c₁ > 0, ∃ C > 0, uniform fun D y =>
  ∃ L : ℕ → ℕ → Block, ∀ k j, ordinaryInput D y k j →
  ordinary D y C₁ c₁ C k j (L k j) ∧ firstBounds D y C k j (L k j) := Four.fourBlock

/-- Lemma B.1 (`sc:lem:bad-block`).
Let 0 ≤ k < j ≤ n, X/ρ² < hⱼ ≤ Y and μ = μ((k,j]). For every A ≥ 1 there is a block 𝓑 on (k,j]
with orthogonal endpoints and Θ(𝓑) ≥ −C(log Λ+μ)−log A. It is compatible with all following
blocks satisfying (B.1)–(B.2) for A, and satisfies them itself for (Λ exp μ)⁶. If (k,j] is not
long it also satisfies (6.14)–(6.15).

In Lean, `bad` states these properties of `b`, using `Block.gain` for Θ, `mu` for μ, `fits` for
compatibility, `Block.absolute` for (B.1)–(B.2) and `Block.small` for (6.14)–(6.15).

Proof. Take two ramp trajectories (Ramp.rampData), tune their endpoints (Join.zetaBounds), check
compatibility and the bounds on triples (Join.checkFits, Join.absolute), and bound Θ
(Join.gainBound). -/
theorem lemma_B_1 :
  ∃ C > 0, uniform fun D y => ∀ k j, k < j → j ≤ D.n →
  X y/rho^2 < D.b j → D.b j ≤ Y D y → ∀ A ≥ 1, ∃ b, bad D y C A k j b := Join.badBlock

/-- Lemma B.2 (`lem:choice`).
Blocks on consecutive nonempty intervals J_l and J_{l+1} are compatible. The blocks on J₁,…,Jₘ
depend on σ only through m and d.

In Lean, `i` is σ, `kept` gives the first m right endpoints, `tailSet` is J_{m+1} and `tag` is
(m,d) with d from `chargeIndex`. `selectBlock` gives `L'`, `tailBlock` supplies the last block
and `fits` gives compatibility.

Proof. Choose both families (Four.ordinaryBlocks, Join.badBlock). Check interior and final joins
(neighborFits, finalFits), then compare selections for a common pair (sameTag). -/
theorem lemma_B_2 :
  ∃ C₁ > 0, ∃ c₁ > 0, ∃ C > 0, ∃ K₀ > 0, ∀ A > 0, uniform fun D y =>
  ∃ L : ℕ → ℕ → Block, (∀ k j, ordinaryInput D y k j → ordinary D y C₁ c₁ C k j (L k j)) ∧
  ∃ B : ℕ → ℕ → ℝ → Block, (∀ k j, k < j → j ≤ D.n →
    X y/rho^2 < D.b j → D.b j ≤ Y D y → ∀ a ≥ 1, bad D y K₀ a k j (B k j a)) ∧
  ∀ T E b, assembly D y C₁ c₁ A T E L b →
  let L' := selectBlock D y T E L b B
  ∀ i ≤ D.n, ∀ j ∈ kept D y T i,
    let R := kept D y T i
    let u := nxt R D.n j
    (u ∈ R → fits (prev R j) j u (L' i j) (L' i u)) ∧
    (u ∉ R → j < i → fits (prev R j) j i (L' i j) (tailBlock D j)) ∧
    ∀ i' ≤ D.n, tag D y T i = tag D y T i' → j ∈ kept D y T i' ∧ L' i j = L' i' j := by
  obtain ⟨C₁,h₁,c₁,h₂,C,hC,hL⟩ := Four.ordinaryBlocks
  obtain ⟨K₀,hK,hB⟩ := Join.badBlock
  refine ⟨_,h₁,_,h₂,_,hC,_,hK,?_⟩
  intro A hA R hR
  obtain ⟨s,hs,m,hm,h⟩ := blockChoice C₁ c₁ C A K₀ h₁ h₂ hC hA hK R hR
  obtain ⟨s',_,m',_,h'⟩ := hL R hR
  obtain ⟨s'',_,m'',_,h''⟩ := hB R hR
  refine ⟨max s (max s' s''),hs.trans (le_max_left ..),
    max m (max m' m''),hm.trans (le_max_left ..),?_⟩
  intro D hd y hy hh
  simp only [max_le_iff] at hy
  let : Nonempty Block := ⟨tailBlock D 0⟩
  choose! L hOrd using h' D (weakenStd hd ((le_max_left ..).trans (le_max_right ..))) y hy.2.1 hh
  choose! B hBad using h'' D (weakenStd hd ((le_max_right ..).trans (le_max_right ..))) y hy.2.2 hh
  exact ⟨L,hOrd,B,hBad,h D (weakenStd hd (le_max_left ..)) y hy.1 hh L hOrd B hBad⟩

/-- Lemma B.3 (`lem:several`).
For finitely many a let fₐ ∈ 𝓕_κ have minimizer zero and iterates xᵢᵃ with x₀ᵃ ≠ 0. For tₐ > 0
with ∑ₐ tₐ ≤ 1 and a choice a(σ), 𝔼 log(‖x_σ^{a(σ)}‖/‖x₀^{a(σ)}‖) ≤ (1/2)𝔼 log(1/t_{a(σ)}).

In Lean, `z a` is the instance, `t a` is tₐ, `pick` is a(σ) and `expectation w` is 𝔼. A zero
`relative` on the support of `w` accounts for log 0 = −∞.

Proof. Control the selected second moment (selectedMoment), then apply Jensen to the weighted
logarithm (jensenLog). -/
theorem lemma_B_3 :
  ∀ κ ≥ (1:ℝ), ∀ n : ℕ, ∀ (h : Fin n → ℝ) (w : Time n → ℝ),
  random κ 1 h w → ∀ m : ℕ, ∀ (z : Fin m → Trial 1 (1/κ)) (t : Fin m → ℝ),
  (∀ a, (z a).o = 0 ∧ (z a).x ≠ 0) → (∀ a, 0 < t a) → (∑ a, t a) ≤ 1 →
  ∀ pick : Time n → Fin m,
    (∃ i, 0 < w i ∧ relative (κ := κ) h (z (pick i)) i = 0) ∨
    expectation w (fun i => log (relative (κ := κ) h (z (pick i)) i)) ≤
      expectation w (fun i => log (1/t (pick i)))/2 := several

/-- Lemma C.1 (`lem:directions`).
The points xᵤ and triples (zᵤ,gᵤ,Φ(zᵤ)) form a block 𝓑ⱼ on (k,j]. For k ≤ u < v₃, Φ(zᵤ) =
⟨gᵤ,zᵤ⟩−P‖Γ₄‖² ≥ c.

In Lean, `a.block D y` is 𝓑ⱼ, `b.ok` is the block condition, `b.q` gives Φ via `Five.phi`,
`a.u.c` is v₃ and `a.G D 3` is Γ₄ with inner product `weighted`.

Proof. Compare each phase against the support directions (SeqFive.activeEq). Check interpolation
(SeqFive.interp) and bound the last differences (SeqFive.lastDiff, SeqFive.beforeLast). -/
theorem lemma_C_1 :
  ∀ A > 0, ∃ c > 0, forFive (fun D y a =>
  let b := a.block D y
  b.ok D a.u.k a.u.j ∧ ∀ i ∈ Ico a.u.k a.u.c,
    b.q i = ⟪b.g i,b.z i⟫_ℝ - P D y * weighted (a.init D y) (a.G D 3) (a.G D 3) ∧ c ≤ b.q i) A := SeqFive.directions

/-- Lemma C.2 (`lem:matching`).
Let C₀ ≥ 1 and y be sufficiently large depending on C₀. Then 𝓑ⱼ is compatible with every block
on (j,j′] whose first point b and triples (z,g,q) satisfy 0 ≤ ⟨g,b⟩ ≤ C₀‖b‖²/X and 0 ≤ ⟨z,b⟩ ≤
3hⱼq+y^(−9)‖b‖².

In Lean, `forFive` gives the range after `C₀` is fixed. `a.block D y` is 𝓑ⱼ. `l` is j′, `b` is
the next block with first point `b.x a.u.j`, `entry` gives the inequalities and `fits` states
compatibility.

Proof. Transfer the estimates through the weighted embedding (SeqFive.embedDot), then verify
both cross inequalities (SeqFive.matching). -/
theorem lemma_C_2 :
  ∀ A > 0, ∀ C₀ ≥ 1, forFive (fun D y a =>
  ∀ l b, Block.ok b D a.u.j l → entry D y C₀ a.u.j l b →
  fits a.u.k a.u.j l (a.block D y) b) A := SeqFive.compatibility

/-- Lemma C.3 (`sc:lem:four-phase`).
For every triple (z,g,q) of 𝓑ⱼ, 0 ≤ ⟨g,xₖ⟩ ≤ C‖xₖ‖²/X and 0 ≤ ⟨z,xₖ⟩ ≤ C‖xₖ‖². If k > 0, then
⟨z,xₖ⟩ ≤ 3hₖq.

In Lean, `b` is `a.block D y`, `k` is `a.u.k`, `b.x k` is xₖ, `b.z i`, `b.g i`, `b.q i` give the
triple and `D.b k` is hₖ.

Proof. Control the two signed sums (SeqFive.signedG, SeqFive.signedZ), estimate the remaining
term (SeqFive.chargeEdge), then combine (SeqFive.edgeBounds). -/
theorem lemma_C_3 :
  ∀ A > 0, ∃ C > 0, forFive (fun D y a =>
  let b := a.block D y
  let k := a.u.k
  ∀ i ∈ Ico k a.u.j,
    ⟪b.g i,b.x k⟫_ℝ ∈ Set.Icc 0 (C*‖b.x k‖^2/X y) ∧
    ⟪b.z i,b.x k⟫_ℝ ∈ Set.Icc 0 (C*‖b.x k‖^2) ∧
    (0 < k → ⟪b.z i,b.x k⟫_ℝ ≤ 3*D.b k*b.q i)) A := SeqFive.edges

end
end Manuscript
