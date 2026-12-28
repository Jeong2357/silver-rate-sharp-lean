-- SPDX-License-Identifier: GPL-3.0-only
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENNReal.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Notation and quantifiers

The constants c and C are existentially quantified before the data. A fixed
absolute bound B in (4.2) may enter later constants. For a sufficiently large
scale, H, κ/H and N(H) have the same lower bound M. Only the upper estimate
uses W/n ≥ M. A term o(1) is bounded by any prescribed positive tolerance
after increasing M. In highAt the tolerance or the lower cutoff s is fixed
first. The predicates uniformAt and centralAt instead give common lower bounds
for every y in the specified interval. Real logarithms are natural logarithms.
-/

/-! Sections 1 and 3. Fin n is zero-based. -/
namespace Manuscript
noncomputable section

/-- ℝ^(d+1) covers every positive finite dimension. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

/-- ρ, the silver ratio. -/
def rho : ℝ := 1 + Real.sqrt 2

/-- p = log₂ ρ, the objective error exponent. -/
def p : ℝ := Real.log rho / Real.log 2

/-- r = 1/p, the step count exponent. -/
def r : ℝ := 1 / p

/-- L-smoothness of f with g = ∇f. -/
def smooth {d : ℕ} (L : ℝ) (f : Space d → ℝ) (g : Space d → Space d) : Prop :=
  (∀ x, HasGradientAt f (g x) x) ∧ ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖

/-- m-strong convexity. For 𝓕_{κ,L} take m = L/κ. For convex f take m = 0. -/
def strong {d : ℕ} (m : ℝ) (f : Space d → ℝ) : Prop :=
  ConvexOn ℝ Set.univ (fun x => f x - m / 2 * ‖x‖ ^ 2)

/-- x⋆ minimizes f globally. -/
def minimizer {d : ℕ} (f : Space d → ℝ) (o : Space d) : Prop :=
  ∀ x, f o ≤ f x

/-- xᵢ after the first i steps. Schedule index 0 stores h₁. -/
def iterate {d n : ℕ} (h : Fin n → ℝ) (g : Space d → Space d)
    (x : Space d) (i : ℕ) : Space d :=
  ((List.ofFn h).take i).foldl (fun y b => y - b • g y) x

/-- Possible output times σ = 0,…,n. -/
abbrev Time (n : ℕ) := Fin (n + 1)

/-- wᵢ = Pr(σ = i) on {0,…,n}. -/
def law {n : ℕ} (w : Time n → ℝ) : Prop :=
  (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1

/-- 𝔼 over σ with probabilities wᵢ. -/
def expectation {n : ℕ} (w F : Time n → ℝ) : ℝ := ∑ i, w i * F i

/-- #{j ≤ i : hⱼ ≥ A}, before averaging at i = σ. -/
def count {n : ℕ} (h : Fin n → ℝ) (i : Time n) (A : ℝ) : ℕ :=
  (((List.ofFn h).take i.val).filter (fun b => decide (A ≤ b))).length

/-- N(A), expected prefix count. -/
def N {n : ℕ} (h : Fin n → ℝ) (w : Time n → ℝ) (A : ℝ) : ℝ :=
  expectation w (fun i => count h i A)

/-- W = Hʳ N(H). -/
def W {n : ℕ} (h : Fin n → ℝ) (w : Time n → ℝ) (H : ℝ) : ℝ :=
  H ^ r * N h w H

/-- H, κ/H and N(H) are all at least M. -/
def large {n : ℕ} (M κ H : ℝ) (h : Fin n → ℝ) (w : Time n → ℝ) : Prop :=
  M ≤ H ∧ M ≤ κ / H ∧ M ≤ N h w H

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace

/-- An instance (d,f,∇f,x⋆,x₀). The class 𝓕_{κ,L} uses m = L/κ. -/
structure Trial (L m : ℝ) where
  d : ℕ
  f : Space d → ℝ
  g : Space d → Space d
  o : Space d
  x : Space d
  reg : smooth L f g
  cvx : strong m f
  opt : minimizer f o

variable {n : ℕ} {L m : ℝ}

/-- Normalized error 2(f(xᵢ) − f⋆)/(L‖x₀ − x⋆‖²). -/
def ratio (h : Fin n → ℝ) (u : Trial L m) (i : ℕ) :=
  2 * (u.f (iterate h u.g u.x i) - u.f u.o) / (L * ‖u.x-u.o‖^2)

/-- The supremum in (1.2) or (1.4), with min_{0≤i≤n} or i = n inside the supremum. -/
def R (L : ℝ) (h : Fin n → ℝ) (best : Bool) : ENNReal :=
  ⨆ u : Trial L 0, ⨆ _ : u.x ≠ u.o,
    if best then ⨅ i : Time n, ENNReal.ofReal (ratio h u i.val)
    else ENNReal.ofReal (ratio h u n)

/-- ‖xᵢ−x⋆‖². -/
def distSq (h : Fin n → ℝ) (u : Trial L m) (i : ℕ) := ‖iterate h u.g u.x i-u.o‖^2

/-- The bound ε‖x₀−x⋆‖² on min_{0≤i≤n} ‖xᵢ−x⋆‖² or on ‖xₙ−x⋆‖², uniformly over 𝓕_{κ,L}. -/
def guarantee (κ L ε : ℝ) (h : Fin n → ℝ) (best : Bool) :=
  ∀ u : Trial L (L/κ), ∃ i : Time n, (best = false → i.val = n) ∧
    distSq h u i.val ≤ ε * ‖u.x-u.o‖^2

/-- xᵢ = x_{i−1} − hᵢ ∇f(x_{i−1}) in (1.1). -/
def gdStep : Prop := ∀ d n : ℕ, ∀ h : Fin n → ℝ, ∀ g : Space d → Space d, ∀ x, ∀ i : Fin n,
  iterate h g x (i.val+1) = iterate h g x i.val - h i • g (iterate h g x i.val)

/-- 1.1 The lower bound c n^(−p) in (1.2). -/
def ConvexLowerBound : Prop := ∃ c > 0, ∀ L > 0, ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
  ENNReal.ofReal (c * (n:ℝ)^(-p)) ≤ R L h true

/-- n ≥ c κʳ log(1/ε) for κ ≥ κ₀, with the chosen output rule. -/
def rate (κ₀ c : ℝ) (best : Bool) := ∀ κ ≥ κ₀, ∀ L > 0, ∀ ε > 0,
  (if best then ε ≤ 1/2 else ε < 1) → ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
  guarantee κ L ε h best → c * κ^r * log (1/ε) ≤ (n:ℝ)

/-- 1.2 Uniform best-iterate contraction requires c κʳ log(1/ε) steps. -/
def StrongLowerBound : Prop := ∀ κ₀ > 1, ∃ c > 0, rate κ₀ c true

/-- 1.3 Bounds at xₙ, with the same c(κ₀) as in (1.3). -/
def LastIterateBounds : Prop :=
  (∃ c > 0, ∀ L > 0, ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
    ENNReal.ofReal (c * (n:ℝ)^(-p)) ≤ R L h false) ∧
  ∀ κ₀ > 1, ∃ c > 0, rate κ₀ c true ∧ rate κ₀ c false

/-- 1.4 The bound c n^(−2p/(1+p)) for infinitely many n in (1.4). -/
def AnytimeLowerBound : Prop := ∃ c > 0, ∀ L > 0, ∀ h : ℕ → ℝ, {n : ℕ | 1 ≤ n ∧
  ENNReal.ofReal (c * (n:ℝ)^(-(2*p/(1+p)))) ≤ R L (fun i : Fin n => h i.val) false}.Infinite

/-- Bounds on f(x)−f(x⋆) in terms of ‖x−x⋆‖² in (3.1). -/
def curvature : Prop := ∀ κ ≥ (1:ℝ), ∀ u : Trial 1 (1/κ), ∀ x,
  1/κ * ‖x-u.o‖^2 ≤ 2*(u.f x-u.f u.o) ∧ 2*(u.f x-u.f u.o) ≤ ‖x-u.o‖^2

/-- (3.2) The same law of σ gives 𝔼‖x_σ−x⋆‖² ≤ ε‖x₀−x⋆‖² for all f ∈ 𝓕_κ and x₀. -/
def random (κ ε : ℝ) (h : Fin n → ℝ) (w : Time n → ℝ) :=
  law w ∧ ∀ u : Trial 1 (1/κ), expectation w (fun i => distSq h u i.val) ≤ ε * ‖u.x-u.o‖^2

/-- 3.1 Existence of the random index σ in (3.2). -/
def RandomIndexClaim : Prop := ∀ κ ≥ (1:ℝ), ∀ ε > 0, ∀ n : ℕ, ∀ h : Fin n → ℝ,
  guarantee κ 1 ε h true → ∃ w, random κ ε h w

/-- 3.2 Expected counts obey N(A) ≤ C n A^(−r). -/
def CountBound : Prop := ∃ C > 0, ∀ κ ≥ (1:ℝ), ∀ n : ℕ, κ^r ≤ (n:ℝ) →
  ∀ (h : Fin n → ℝ) (w : Time n → ℝ), random κ 1 h w →
  ∀ A : ℝ, 0 < A → A ≤ κ → N h w A ≤ C * (n:ℝ) * A^(-r)

/-- 𝔼∑_{i≤σ} φ(hᵢ) for a function φ of one step. -/
def prefixSum (h : Fin n → ℝ) (w : Time n → ℝ) (f : ℝ → ℝ) :=
  expectation w (fun i => (((List.ofFn h).take i.val).map f).sum)

/-- The integral of N(u) on [0,A] in (3.3). -/
def layer : Prop := ∀ n : ℕ, ∀ (h : Fin n → ℝ) (w : Time n → ℝ), law w → ∀ A > 0,
  prefixSum h w (fun b => min (max b 0) A) = ∫ u in (0:ℝ)..A, N h w u

/-- (log|1−λhᵢ|)⁻ for b = hᵢ and t = λ. -/
def loss (b t : ℝ) := max 0 (-log |1-t*b|)

/-- 𝔼∑_{i≤σ} [log(1+λ|hᵢ|)+(log|1−λhᵢ|)⁻] in (3.4), with t = λ. -/
def charge (h : Fin n → ℝ) (w : Time n → ℝ) (t : ℝ) :=
  prefixSum h w (fun b => log (1+t*|b|) + loss b t)

/-- 3.3 The integral in (3.4) and the bound for log(κ/A) log(1/ε) in (3.5). -/
def QuadraticAverages : Prop := ∃ C > 0, ∀ κ ≥ (1:ℝ), ∀ ε > 0, ε ≤ 1 → ∀ n : ℕ,
  ∀ (h : Fin n → ℝ) (w : Time n → ℝ), random κ ε h w →
  ∀ A : ℝ, 1 ≤ A → A ≤ κ →
    (∫ t in 1/κ..1/A, charge h w t / t) ≤ C/A * (∫ u in (0:ℝ)..A, N h w u) ∧
    log (κ/A)*log (1/ε) ≤ C/A * (∫ u in (0:ℝ)..A, N h w u)

/-- Sₙ, total positive part of the steps. -/
def S (h : Fin n → ℝ) := ∑ i, max (h i) 0

/-- The estimate using Sₙ in (3.7). -/
def anytimeSum : Prop := ∀ n : ℕ, 1 ≤ n → ∀ h : Fin n → ℝ,
  ENNReal.ofReal (1/(8*(1+S h))) ≤ R 1 h false

/-- The estimate at hₙ = max_{i≤n} hᵢ in (3.8). -/
def anytimeMax : Prop := ∃ C > 0, ∀ n : ℕ, ∀ h : Fin (n+1) → ℝ,
  2 ≤ h (Fin.last n) → (∀ i, h i ≤ h (Fin.last n)) → R 1 h false ≤ 1/16 →
  h (Fin.last n) ≤ C * sqrt (R 1 h false).toReal * S h

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

/-- Data (n,h,σ,κ,H) for Sections 4–7. The law of σ is stored as w. -/
structure Data where
  n : ℕ
  h : Fin n → ℝ
  w : Time n → ℝ
  κ : ℝ
  H : ℝ

/-- One-based hⱼ, extended by zero outside the schedule. -/
def Data.b (D : Data) (j : ℕ) := if j = 0 then 0 else (List.ofFn D.h)[j-1]?.getD 0

/-- W at the fixed H. -/
def Data.mass (D : Data) := W D.h D.w D.H

/-- 𝔼 over σ for a function of a natural number. -/
def Data.avg (D : Data) (f : ℕ → ℝ) := expectation D.w (fun i => f i.val)

/-- (3.2) at ε = 1, hᵢ ≠ κ, the size conditions and (4.1)–(4.2) with absolute constant B. -/
def Data.std (D : Data) (B M : ℝ) : Prop :=
  1 < D.κ ∧ 0 < D.H ∧ 4*D.H ≤ D.κ ∧ 1 ≤ N D.h D.w D.H ∧
  large M D.κ D.H D.h D.w ∧ random D.κ 1 D.h D.w ∧ (∀ i, D.h i ≠ D.κ) ∧
  (∀ A : ℝ, 0 < A → A ≤ D.H → N D.h D.w A ≤ D.mass*A^(-r)) ∧
  prefixSum D.h D.w (fun x => loss x (1/D.κ)) ≤ B*N D.h D.w D.H/log (D.κ/D.H)

/-- W/n ≥ M, the extra hypothesis of the upper bound. -/
def abundant (D : Data) (M : ℝ) := M ≤ D.mass / (D.n:ℝ)

/-- 4.1 Failure of the count bound gives arbitrarily large H, κ/H, N(H) and W/n. -/
def NormalizationClaim : Prop := ¬CountBound → ∃ B > 0, ∀ M ≥ (1:ℝ), ∃ D : Data, D.std B M ∧ abundant D M

/-- Threshold X = exp y. -/
def X (y : ℝ) := exp y

/-- Λ = min{y⁸,(κ/X)^(1/4)} in (4.3). -/
def Λ (D : Data) (y : ℝ) := min (y^8) ((D.κ/X y)^((1:ℝ)/4))

/-- P = X/Λ, regularization inside the logarithm. -/
def P (D : Data) (y : ℝ) := X y / Λ D y

/-- Y = XΛ, the long-interval threshold. -/
def Y (D : Data) (y : ℝ) := X y * Λ D y

/-- t = t_* is the positive solution of exp(t)t³² = H. -/
def star (t H : ℝ) := 0 < t ∧ exp t * t^32 = H

/-- S_I = ∑_{i∈I} hᵢ⁺ for I = (k,j), in Sections 2 and 4 onwards. -/
def sumPos (D : Data) (k j : ℕ) := ∑ i ∈ Ioo k j, max (D.b i) 0

/-- The cuts at threshold X = exp y, namely the indices j with hⱼ > X. -/
def cuts (D : Data) (y : ℝ) := (Icc 1 D.n).filter (fun j => X y < D.b j)

/-- kⱼ, the preceding element of T, or 0 when j is first. -/
def prev (T : Finset ℕ) (j : ℕ) := (T.filter (· < j)).sup id

/-- j′, the next element of T after j, or n+1 if there is none. -/
def nxt (T : Finset ℕ) (n j : ℕ) := n+1 - (T.filter (j < ·)).sup (fun i => n+1-i)

/-- k in I_v^− = (k,v) when v is removed. Equal steps on the left are still cuts. -/
def before (D : Data) (v : ℕ) :=
  prev ((Icc 1 D.n).filter (fun i => D.b v ≤ D.b i)) v

/-- u in I_v^+ = (v,u) when v is removed. Equal steps on the right are gone. Use n+1 if u is absent. -/
def afterCut (D : Data) (v : ℕ) :=
  nxt ((Icc 1 D.n).filter (fun i => D.b v < D.b i)) D.n v

/-- D = min{1,(a−ρ)²+(b−ρ)²} in Lemma 5.1. -/
def dev (a b : ℝ) := min 1 ((a-rho)^2+(b-rho)^2)

/-- D_v in (4.5), equal to 1 when there is no next cut. -/
def deviation (D : Data) (v : ℕ) :=
  if afterCut D v ≤ D.n then dev (sumPos D (before D v) v/D.b v)
    (sumPos D v (afterCut D v)/D.b v) else 1

/-- 𝔼∑_{v≤σ, s<y_v≤t} h_vʳ f(v) with y_v = log h_v. For t = t_* and f(v) = D_v this is 𝒟(s). -/
def weight (D : Data) (s t : ℝ) (f : ℕ → ℝ) :=
  D.avg fun i => ∑ v ∈ (Icc 1 i).filter (fun v =>
    0 < D.b v ∧ log (D.b v) ∈ Set.Ioc s t), D.b v ^ r * f v

/-- W + 𝒟(s) at t = t_*. -/
def total (D : Data) (s t : ℝ) := D.mass + weight D s t (deviation D)

/-- γ = p/(2 − √2). -/
def gamma := p / (2 - sqrt 2)

/-- F(y), scaled expected sum of regularized logarithms (4.4). -/
def F (D : Data) (y : ℝ) := X y ^ r * D.avg fun i =>
  ∑ j ∈ (cuts D y).filter (· ≤ i), log ((sumPos D (prev (cuts D y) j) j + P D y)/D.b j)

/-- U(y), the auxiliary sum of powers in Section 5. -/
def U (D : Data) (y : ℝ) := gamma * D.avg fun i =>
  ∑ j ∈ (cuts D y).filter (· ≤ i), (sumPos D (prev (cuts D y) j) j)^r

/-- F(s) + r∫_s^{log H} F(y) dy, the common left side of (4.7) and (4.8). -/
def joint (D : Data) (s : ℝ) := F D s + r * (∫ y in s..log D.H, F D y)

/-- Unit interval estimate for the sum of h_vʳ in (4.6). -/
def unitEstimate : Prop := ∃ C > 0, ∀ B > (0:ℝ), ∀ M > (0:ℝ), ∀ D : Data, D.std B M →
  ∀ t ≤ log D.H, weight D t (t+1) (fun _ => 1) ≤ exp (r*(t+1))*N D.h D.w (exp t) ∧
    exp (r*(t+1))*N D.h D.w (exp t) ≤ C*D.mass

/-- For all sufficiently large s, then sufficiently large M depending on s. -/
def highAt (B : ℝ) (f : Data → ℝ → ℝ → Prop) : Prop :=
  ∃ s₀ ≥ (1:ℝ), ∀ s ≥ s₀, ∃ M ≥ (1:ℝ),
    ∀ D : Data, D.std B M →
    ∀ t, star t D.H → f D s t

/-- 4.2 Upper bound −c(W+𝒟(s)). -/
def JointUpperBound : Prop := ∃ c > 0, ∃ s₀ ≥ (1:ℝ), ∀ s ≥ s₀, ∀ B > (0:ℝ),
  ∃ M ≥ (1:ℝ), ∀ D : Data, D.std B M → abundant D M → ∀ t,
  star t D.H → joint D s ≤ -c * total D s t

/-- 4.3 Lower bound −C s^(−c)(W+𝒟(s)). -/
def JointLowerBound : Prop := ∀ B > (0:ℝ), ∃ C > 0, ∃ c > (0:ℝ),
  highAt B (fun D s t => -(C*s^(-c)) * total D s t ≤ joint D s)

/-- f₀(x) = γxʳ − log x. -/
def f₀ (x : ℝ) := gamma*x^r - log x

/-- The lower bound cD for f₀(a)+f₀(b)−f₀(z) in (5.2). -/
def sharpZero : Prop := ∃ c > 0, ∀ a b z : ℝ, 0 < a → 0 < b → a ≤ z → z ≤ a+b+1 →
  c*dev a b ≤ f₀ a + f₀ b - f₀ z

/-- 5.1 The logarithmic inequality (5.1) with the terms cD−Cηʳ. -/
def MergeInequality : Prop := ∃ c > 0, ∃ C > 0, ∀ a b η : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ η →
  η ≤ 1 → 0 < a+η → 0 < b+η →
  gamma*((a+b+1)^r-a^r-b^r)+c*dev a b-C*η^r ≤ log ((a+b+1+η)/((a+η)*(b+η)))

/-- The contribution of a single interval to U−F in (5.4). -/
def singleInterval : Prop := ∀ S x h z : ℝ, 0 ≤ S → 0 < x → x ≤ h → 0 < z →
  gamma*S^r-x^r*log ((S+z)/h) ≥ gamma*S^r-p*(S+z)^r+p*x^r ∧
  gamma*S^r-p*(S+z)^r+p*x^r ≥ p*(x^r-z^r)

/-- ℰ(y), the error in (6.2). -/
def errorTerm (D : Data) (y : ℝ) :=
  y^((-6:ℝ)/5)+(X y/D.H)^((1:ℝ)/30)*
    (1/log (log D.H)+1/log (D.κ/D.H)+1/sqrt (N D.h D.w D.H))

/-- Uniform for large M and y₀, throughout y₀ ≤ y < log H. -/
def uniformAt (B : ℝ) (f : Data → ℝ → Prop) :=
  ∃ y₀ ≥ (1:ℝ), ∃ M ≥ (1:ℝ), ∀ D : Data, D.std B M →
    ∀ y ≥ y₀, y < log D.H → f D y

/-- Uniform threshold assertion for each absolute B. -/
def uniform (f : Data → ℝ → Prop) := ∀ B > 0, uniformAt B f

/-- 6.1 The bound F(y) ≥ −CW(1/y+ℰ(y)). -/
def ThresholdFloor : Prop := ∀ B > 0, ∃ C > 0, uniformAt B fun D y =>
  -C*D.mass*(1/y+errorTerm D y) ≤ F D y

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

/-- A block 𝓑 with points xᵢ and triples (zᵢ,gᵢ,qᵢ). -/
structure Block where
  dim : ℕ
  x : ℕ → Space dim
  z : ℕ → Space dim
  g : ℕ → Space dim
  q : ℕ → ℝ

/-- qᵢ* = ⟨gᵢ,zᵢ⟩ − qᵢ. -/
def Block.dual (b : Block) (i : ℕ) := ⟪b.g i, b.z i⟫_ℝ - b.q i

/-- Conditions on xᵢ and (zᵢ,gᵢ,qᵢ) in (6.8)–(6.9) for a block on (k,j]. -/
def Block.ok (b : Block) (D : Data) (k j : ℕ) :=
  k < j ∧ j ≤ D.n ∧ b.x k ≠ 0 ∧ b.x j ≠ 0 ∧ ∀ i ∈ Ico k j,
  b.x i = b.z i + b.g i ∧ 0 ≤ b.q i ∧ 0 ≤ b.dual i ∧
  b.x (i+1) = (1-D.b (i+1)) • b.g i + (1-D.b (i+1)/D.κ) • b.z i ∧
  ∀ u ∈ Ico k j, ⟪b.g i,b.z u⟫_ℝ ≤ b.dual i + b.q u

/-- Orthogonality xₖ ⟂ xⱼ. -/
def Block.turn (b : Block) (k j : ℕ) := ⟪b.x k,b.x j⟫_ℝ = 0

/-- Θ(𝓑) = log(‖xⱼ‖/‖xₖ‖). -/
def Block.gain (b : Block) (k j : ℕ) := log (‖b.x j‖/‖b.x k‖)

/-- Compatibility of consecutive blocks on (k,j] and (j,j′] in (6.10)–(6.11). -/
def fits (k j l : ℕ) (a b : Block) :=
  ∀ i ∈ Ico k j, ∀ u ∈ Ico j l,
  ⟪a.z i,a.x j⟫_ℝ * ⟪b.g u,b.x j⟫_ℝ ≤ ‖b.x j‖^2*a.q i + ‖a.x j‖^2*b.dual u ∧
  ⟪a.g i,a.x j⟫_ℝ * ⟪b.z u,b.x j⟫_ℝ ≤ ‖b.x j‖^2*a.dual i + ‖a.x j‖^2*b.q u

/-- 6.2 One f ∈ 𝓕_κ realizes rotated and scaled copies of 𝓑₁,…,𝓑ₘ. -/
def GluingClaim : Prop := ∀ D : Data, 1 ≤ D.κ → ∀ (m : ℕ) (j : ℕ → ℕ) (b : ℕ → Block),
  1 ≤ m → j 0 = 0 → j m ≤ D.n → (∀ a < m, (b a).ok D (j a) (j (a+1))) →
  (∀ a, a+1 < m → (b a).turn (j a) (j (a+1)) ∧
    fits (j a) (j (a+1)) (j (a+2)) (b a) (b (a+1))) →
  ∃ u : Trial 1 (1/D.κ), u.o = 0 ∧ u.x ≠ 0 ∧ ∀ a < m, ∃ t > (0:ℝ),
    ∃ T : Space (b a).dim →ₗᵢ[ℝ] Space u.d, ∀ i ∈ Icc (j a) (j (a+1)),
      iterate D.h u.g u.x i = t • T ((b a).x i)

/-- A long interval J has ∑_{i∈J} |hᵢ| > Y. -/
def long (D : Data) (y : ℝ) (J : Finset ℕ) := Y D y < ∑ i ∈ J, |D.b i|

/-- μ(J) in (6.18), summed over the steps in J. -/
def mu (D : Data) (y : ℝ) (J : Finset ℕ) :=
  ∑ i ∈ J, (log (1+|D.b i| / Y D y)+loss (D.b i) (1/D.κ))

/-- ∑_{k<i<w} hᵢ⁻ in (6.17). -/
def sumNeg (D : Data) (k w : ℕ) := ∑ i ∈ Ioo k w, max (-(D.b i)) 0

/-- Existence of w ∈ I satisfying (6.17). -/
def negEvent (D : Data) (y : ℝ) (k j : ℕ) :=
  ∃ w ∈ Ioo k j, X y*y^((-1:ℝ)/5) < min (D.b w) (sumNeg D k w)

/-- τⱼ in (6.21), with k = kⱼ. -/
def tau (D : Data) (y C₁ c₁ : ℝ) (k j : ℕ) :=
  log (D.b j / (sumPos D k j + P D y/6)) +
  if sumPos D k j ≤ 6*X y ∧ negEvent D y k j then c₁*y^((-1:ℝ)/5) else -C₁/y

/-- Bounds (6.14)–(6.15) on the triples and b = xₖ. -/
def Block.small (b : Block) (D : Data) (y : ℝ) (k j : ℕ) :=
  ∀ i ∈ Ico k j, ⟪b.z i,b.x k⟫_ℝ ∈ Set.Icc 0 ((Λ D y)^6*‖b.x k‖^2) ∧
    ⟪b.g i,b.x k⟫_ℝ ∈ Set.Icc 0 ((Λ D y)^6*‖b.x k‖^2/Y D y)

/-- Bounds (B.1)–(B.2) for A. -/
def Block.absolute (b : Block) (D : Data) (y A : ℝ) (k j : ℕ) :=
  ∀ i ∈ Ico k j, |⟪b.z i,b.x k⟫_ℝ| ≤ A*‖b.x k‖^2 ∧
    |⟪b.g i,b.x k⟫_ℝ| ≤ A*‖b.x k‖^2/Y D y

/-- (k,j] is not long and hⱼ > X/ρ², as in Proposition 6.3. -/
def ordinaryInput (D : Data) (y : ℝ) (k j : ℕ) := k < j ∧ j ≤ D.n ∧
  ¬long D y (Ioc k j) ∧ X y/rho^2 < D.b j

/-- Properties of ℒ in Proposition 6.3, including the lower bound on Θ(ℒ). -/
def ordinary (D : Data) (y C₁ c₁ C : ℝ) (k j : ℕ) (b : Block) :=
  b.ok D k j ∧ b.turn k j ∧ b.small D y k j ∧
  tau D y C₁ c₁ k j - C/Λ D y ≤ b.gain k j ∧
  ∀ l a, Block.ok a D j l → a.small D y j l → fits k j l b a

/-- Bounds on inner products with b = xₖ and on ‖b‖ in (A.15)–(A.18). -/
def firstBounds (D : Data) (y C : ℝ) (k j : ℕ) (b : Block) :=
  (∀ i ∈ Ico k j, ⟪b.g i,b.x k⟫_ℝ ∈ Set.Icc 0 (C*‖b.x k‖) ∧
    ⟪b.z i,b.x k⟫_ℝ ∈ Set.Icc 0 (‖b.x k‖*b.q i+C*(X y)^2/(Λ D y)^4)) ∧
  ‖b.x k‖ ≤ (1+C/y+C/Λ D y)*(sumPos D k j+P D y/6) ∧
  ∀ w ∈ Ioo k j, 1 < D.b w → D.b w-C*sumNeg D k w ≤ ‖b.x k‖

/-- 6.3 Existence of ℒ on (k,j] with xₖ ⟂ xⱼ. -/
def OrdinaryBlocks : Prop := ∃ C₁ > 0, ∃ c₁ > 0, ∃ C > 0, uniform fun D y =>
  ∀ k j, ordinaryInput D y k j → ∃ b, ordinary D y C₁ c₁ C k j b

/-- A.4 Estimates on b = xₖ for the same ℒ as in Proposition 6.3. -/
def FirstPoint : Prop := ∃ C₁ > 0, ∃ c₁ > 0, ∃ C > 0, uniform fun D y =>
  ∃ L : ℕ → ℕ → Block, ∀ k j, ordinaryInput D y k j →
  ordinary D y C₁ c₁ C k j (L k j) ∧ firstBounds D y C k j (L k j)

/-- 6.4 Bound for 𝔼(m log Λ + μ((0,σ])) for disjoint long intervals J₁,…,Jₘ. -/
def ExceptionalCost : Prop := ∀ B > 0, ∃ C > 0, uniformAt B fun D y =>
  ∀ σfamily : ℕ → Finset (ℕ × ℕ),
    (∀ i ≤ D.n, ∀ a ∈ σfamily i, a.1 < a.2 ∧ a.2 ≤ i ∧ long D y (Ioc a.1 a.2)) →
    (∀ i ≤ D.n, ∀ a ∈ σfamily i, ∀ b ∈ σfamily i, a ≠ b →
      Disjoint (Ioc a.1 a.2) (Ioc b.1 b.2)) →
    D.avg (fun i => (σfamily i).card * log (Λ D y) + mu D y (Ioc 0 i)) ≤
      C*D.mass*(X y)^(-r)*errorTerm D y

/-- The allowed division points T in (6.20). -/
def admissibleT (D : Data) (y : ℝ) (T : Finset ℕ) :=
  cuts D y ⊆ T ∧ T ⊆ (Icc 1 D.n).filter (fun i => X y/rho^2 < D.b i)

/-- Hypotheses of Proposition 6.5 on T, T′ (E), ℒ (L) and 𝓑ⱼ (b j). A is the constant in (c). -/
def assembly (D : Data) (y C₁ c₁ A : ℝ) (T E : Finset ℕ) (L : ℕ → ℕ → Block)
    (b : ℕ → Block) :=
  admissibleT D y T ∧ E ⊆ T ∧ ∀ j ∈ E,
  let k := prev T j
  let u := nxt T D.n j
  let v := nxt T D.n u
  v ∈ T ∧ u ∈ T ∧ j < u ∧ u < v ∧ (b j).ok D k j ∧ (b j).turn k j ∧
  (b j).small D y k j ∧ ¬long D y (Ioc k j) ∧ ¬long D y (Ioc j u) ∧
  ¬long D y (Ioc u v) ∧ (k ≠ 0 → D.b k ≤ Y D y) ∧ fits k j u (b j) (L j u) ∧
  (u ∈ E → fits k j u (b j) (b u)) ∧ (b j).gain k j ≤ tau D y C₁ c₁ k j + A

/-- 6.5 The expected sum of Θ(𝓑ⱼ) for j ∈ T′ and τⱼ for j ∈ T ∖ T′ up to σ. -/
def AssemblyBound : Prop := ∀ C₁ c₁ C A : ℝ, 0 < C₁ → 0 < c₁ → 0 < C → 0 < A →
  ∀ B > 0, ∃ K > 0, uniformAt B fun D y =>
  ∀ L : ℕ → ℕ → Block, (∀ k j, ordinaryInput D y k j → ordinary D y C₁ c₁ C k j (L k j)) →
  ∀ T E b, assembly D y C₁ c₁ A T E L b →
  D.avg (fun i => ∑ j ∈ T.filter (· ≤ i), if j ∈ E then (b j).gain (prev T j) j
    else tau D y C₁ c₁ (prev T j) j) ≤ K*D.mass*(X y)^(-r)*errorTerm D y

/-- Properties of 𝓑 in Lemma B.1, including compatibility for A. -/
def bad (D : Data) (y C A : ℝ) (k j : ℕ) (b : Block) :=
  let m := mu D y (Ioc k j)
  b.ok D k j ∧ b.turn k j ∧ -C*(log (Λ D y)+m)-log A ≤ b.gain k j ∧
  (∀ l a, Block.ok a D j l → a.absolute D y A j l → fits k j l b a) ∧
  b.absolute D y ((Λ D y*exp m)^6) k j ∧ (¬long D y (Ioc k j) → b.small D y k j)

/-- B.1 Existence of 𝓑 with Θ(𝓑) ≥ −C(log Λ+μ)−log A. -/
def BadBlockClaim : Prop := ∃ C > 0, uniform fun D y => ∀ k j, k < j → j ≤ D.n →
  X y/rho^2 < D.b j → D.b j ≤ Y D y → ∀ A ≥ 1, ∃ b, bad D y C A k j b

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

/-- δ = y^(−1/50). -/
def δ (y : ℝ) := y^((-1:ℝ)/50)

/-- y^(−1/5) in (G2)–(G4). -/
def margin (y : ℝ) := y^((-1:ℝ)/5)

/-- A regular v has 1 < y_v < log H and D_v ≤ y_v^(−4/5), with y_v = log h_v. -/
def regular (D : Data) (v : ℕ) :=
  0 < D.b v ∧ 1 < log (D.b v) ∧ log (D.b v) < log D.H ∧
  deviation D v ≤ (log (D.b v))^((-4:ℝ)/5)

/-- (G1) The interval (k,j] is not long and hₖ,hⱼ ≤ δ^(−1/2)X, where h₀ = 0. -/
def G1 (D : Data) (y : ℝ) (k j : ℕ) :=
  ¬long D y (Ioc k j) ∧ (k ≠ 0 → D.b k ≤ (δ y)^((-1:ℝ)/2)*X y) ∧ D.b j ≤ (δ y)^((-1:ℝ)/2)*X y

/-- (G2) The positive steps ≤ X y^(−1/5) in I sum to at most δX. -/
def G2 (D : Data) (y : ℝ) (k j : ℕ) :=
  (∑ v ∈ (Ioo k j).filter (fun v => 0 < D.b v ∧ D.b v ≤ X y*margin y), D.b v) ≤ δ y * X y

/-- (G3) Steps h_v > X y^(−1/5) in [k,j] are regular and satisfy |y−y_v| > y^(−1/5). -/
def G3 (D : Data) (y : ℝ) (k j : ℕ) :=
  ∀ v ∈ Icc k j, X y*margin y < D.b v → regular D v ∧ margin y < |y-log (D.b v)|

/-- (G4) ∑_{k<i<w} hᵢ⁻ ≤ X y^(−1/5) when w ∈ I and h_w > X y^(−1/5). -/
def G4 (D : Data) (y : ℝ) (k j : ℕ) :=
  ∀ w ∈ Ioo k j, X y*margin y < D.b w → sumNeg D k w ≤ X y*margin y

/-- Conjunction of (G1)–(G3). -/
def preGood (D : Data) (y : ℝ) (j : ℕ) :=
  let k := prev (cuts D y) j
  G1 D y k j ∧ G2 D y k j ∧ G3 D y k j

/-- j ∈ 𝒢(y), a cut satisfying (G1)–(G4). -/
def good (D : Data) (y : ℝ) (j : ℕ) :=
  j ∈ cuts D y ∧ preGood D y j ∧ G4 D y (prev (cuts D y) j) j

/-- T′, the j ∈ 𝒢(y) whose next two cuts exist and belong to 𝒢(y). -/
def better (D : Data) (y : ℝ) :=
  (cuts D y).filter fun j =>
    let u := nxt (cuts D y) D.n j
    good D y j ∧ good D y u ∧ good D y (nxt (cuts D y) D.n u)

/-- All v with h_v > X/ρ^ℓ, before removing the interiors of intervals ending in T′. -/
def level (D : Data) (y : ℝ) (l : ℕ) :=
  (Icc 1 D.n).filter fun i => X y/rho^l < D.b i

/-- T_ℓ, the v with h_v > X/ρ^ℓ outside (k,j) for every j ∈ T′. -/
def partitionCuts (D : Data) (y : ℝ) (l : ℕ) :=
  (level D y l).filter fun i =>
    ∀ j ∈ better D y, i ∉ Ioo (prev (cuts D y) j) j

/-- 𝔼 #{v ∈ T : v ≤ σ}. -/
def ecount (D : Data) (T : Finset ℕ) := D.avg fun i => ((T.filter (· ≤ i)).card : ℝ)

/-- M(y), counting violations of (G1)–(G3) and nonregular v with X/ρ² < h_v ≤ X in expectation. -/
def missed (D : Data) (y : ℝ) :=
  ecount D ((cuts D y).filter (fun j => ¬preGood D y j)) +
  ecount D ((level D y 2).filter (fun v => D.b v ≤ X y ∧ ¬regular D v))

/-- M₀(y), the expected number of cuts up to σ violating only (G4). -/
def missedNeg (D : Data) (y : ℝ) :=
  ecount D ((cuts D y).filter (fun j => preGood D y j ∧ ¬good D y j))

/-- Uniform middle range y₀ ≤ y ≤ t⋆. -/
def centralAt (B : ℝ) (f : Data → ℝ → Prop) :=
  ∃ s₀ ≥ (1:ℝ), ∃ M ≥ (1:ℝ), ∀ D : Data, D.std B M →
    ∀ t, star t D.H → ∀ y ∈ Set.Icc s₀ t, f D y

/-- Middle range for each absolute B. -/
def central (f : Data → ℝ → Prop) := ∀ B > 0, centralAt B f

/-- k,j and the indices v₁,v₂,v₃, stored as a,b,c. -/
structure Split where
  k : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  j : ℕ

namespace Split

/-- v₁ < v₂ < v₃ and the sets of steps above X/ρ and X/ρ² in (7.3)–(7.4). -/
def pivots (u : Split) (D : Data) (y : ℝ) :=
  u.k = prev (cuts D y) u.j ∧ u.j ∈ cuts D y ∧
  u.k < u.a ∧ u.a < u.b ∧ u.b < u.c ∧ u.c < u.j ∧
  (Ioo u.k u.j).filter (fun v => X y/rho < D.b v) = {u.b} ∧
  (Ioo u.k u.j).filter (fun v => X y/rho^2 < D.b v) = {u.a,u.b,u.c}

/-- The four open intervals (v_{i−1},vᵢ), with v₀ = k and v₄ = j. -/
def intervals (u : Split) : Finset (ℕ × ℕ) := {(u.k,u.a),(u.a,u.b),(u.b,u.c),(u.c,u.j)}

/-- The estimates up to factors 1+O(y^(−2/5)) and the exact I_v in Lemma 7.1. -/
def shape (u : Split) (D : Data) (y C : ℝ) :=
  let tol := C*y^((-2:ℝ)/5)
  let rel := fun a b : ℝ => |a-b| ≤ tol*b
  rel (D.b u.a) (D.b u.b/rho) ∧ rel (D.b u.c) (D.b u.b/rho) ∧
  (∀ e ∈ u.intervals, rel (sumPos D e.1 e.2) (D.b u.b) ∧
    ∃ i ∈ Ioo e.1 e.2, (∀ v ∈ Ioo e.1 e.2, D.b v ≤ D.b i) ∧ rel (D.b i) (D.b u.b/rho^2)) ∧
  before D u.a = u.k ∧ afterCut D u.a = u.b ∧ before D u.b = u.k ∧
  afterCut D u.b = u.j ∧ before D u.c = u.b ∧ afterCut D u.c = u.j

/-- A cut j ∈ 𝒢(y) together with the indices satisfying (7.3)–(7.4). -/
def valid (u : Split) (D : Data) (y : ℝ) := u.pivots D y ∧ good D y u.j
end Split

/-- 7.1 The estimates on v₁,v₂,v₃ under (G2) and (G3). -/
def SplitGeometry : Prop := ∃ C > 0, central fun D y =>
  ∀ j ∈ cuts D y, ∀ k, k = prev (cuts D y) j → G2 D y k j → G3 D y k j →
  sumPos D k j ≤ 6*X y ∧ ∃ u : Split, u.j = j ∧ u.pivots D y ∧ u.shape D y C

/-- f′(x) for the scalar recurrence with parameter η. -/
def slope (κ η x : ℝ) := x/κ + (1-1/κ)*min 1 (max 0 (x-η))

/-- ξᵤ and the bounds involving S_{(u,v)} in Lemma 7.2. -/
def scalar (D : Data) (y C : ℝ) (u : Split) (v : ℕ) (ξ : ℕ → ℝ) :=
  let η := if v = u.j then P D y else 0
  ξ (v-1) = 1+η ∧
  (∀ i ∈ Ioo u.k v, ξ i = ξ (i-1)-D.b i*slope D.κ η (ξ (i-1))) ∧
  ∀ i ∈ Ico u.k v, 0 < ξ i ∧ sumPos D i v-C*δ y*X y ≤ ξ i ∧ ξ i ≤ sumPos D i v+C*P D y

/-- 7.2 Positive solutions ξₖ,…,ξ_{v−1} with ξ_{v−1} = 1+η. -/
def ScalarPaths : Prop := ∃ C > 0, central fun D y => ∀ u : Split, u.valid D y →
  ∀ v ∈ ({u.a,u.b,u.c,u.j} : Finset ℕ), ∃ ξ, scalar D y C u v ξ

/-- 7.5 The expected count for T_ℓ ∖ T′ is at most C(1+M(y)+M₀(y)). -/
def RemainingCuts : Prop := ∃ C > 0, central fun D y => ∀ l : ℕ, l ≤ 2 →
  ecount D (partitionCuts D y l \ better D y) ≤ C*(1+missed D y+missedNeg D y)

/-- F(y)/6 + F(y−log ρ) + (4/3)F(y−2 log ρ). -/
def three (D : Data) (y : ℝ) :=
  F D y/6+F D (y-log rho)+4/3*F D (y-2*log rho)

/-- 7.6 The three values of F are bounded below in terms of M(y) and ℰ(y). -/
def ThreeThresholds : Prop := ∀ B > 0, ∃ C > 0, centralAt B fun D y =>
  -(C*X y^r/y)*missed D y-C*D.mass*errorTerm D y ≤ three D y

/-- 7.7 The integral of Xʳ M(y)/y is at most C s^(−c)(W+𝒟(s)). -/
def FewDefects : Prop := ∀ B > 0, ∃ C > 0, ∃ c > (0:ℝ), highAt B fun D s t =>
  (∫ y in s..t, X y^r*missed D y/y) ≤ C*s^(-c)*total D s t

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

/-- ℝ⁵ with coordinates indexed by the five sets V in (7.11). -/
abbrev Row := Fin 5 → ℝ

/-- β_V in (7.13), equal to 2 for V = {v₂} and 1 otherwise. -/
def beta : Row := ![1,2,1,1,1]

/-- (−1)^(#V), the signs in (7.15). -/
def signs : Row := ![1,-1,1,1,-1]

/-- The five subsets V of {v₁,v₂,v₃} in the column order of (7.11). -/
def subsets (u : Split) : Fin 5 → Finset ℕ :=
  ![∅,{u.b},{u.a,u.b},{u.b,u.c},{u.a,u.b,u.c}]

/-- θ_V, the sum of logarithms in (7.16). -/
def theta (D : Data) (y : ℝ) (u : Split) (v : Fin 5) :=
  let J := insert u.j (subsets u v)
  ∑ j ∈ J, log (D.b j/(sumPos D (prev (insert u.k J) j) j+P D y/6))

/-- θ(j) = (1/6)∑_V β_V θ_V in (7.17). -/
def mean (a : Row) := (∑ i, beta i*a i)/6

/-- ⟨x,z⟩ from (7.13), using a = xₖ in the weights β_V/|xₖ^V|. -/
def weighted (a x z : Row) := ∑ i, beta i/|a i| * x i * z i

/-- Multiplication by √(β_V/|xₖ^V|) in each coordinate realizes (7.13) in Euclidean space. -/
def embed (a x : Row) : Space 4 :=
  WithLp.toLp 2 (fun i => sqrt (beta i/|a i|) * x i)

/-- The leading values of Γᵢ^V in (7.11), in order i = 1,2,3,4. -/
def ideal : Fin 4 → Row :=
  ![![1,-rho,rho^2,rho,-rho^2],![1,-rho,-rho,rho,rho],![1,1,1,-rho,-rho],![1,1,1,1,1]]

/-- The seven leading inner products with Γ₄ in (C.3). -/
def expectations : Fin 7 → ℝ := ![6,2-2*sqrt 2,-sqrt 2,-sqrt 2,4,1,-sqrt 2]

/-- The indicator of vᵢ ∉ V used to obtain Γ̂ᵢ from Γᵢ in Appendix C. -/
def mask (i : Fin 3) : Row :=
  ![![1,1,0,1,0],![1,0,0,0,0],![1,1,1,0,0]] i

/-- Γ₄, Γ₃, Γ₂, Γ₁, Γ̂₃, Γ̂₂, Γ̂₁ in the order of (C.3). -/
def dirs (G : Fin 4 → Row) : Fin 7 → Row :=
  ![G 3,G 2,G 1,G 0,mask 2 * G 2,mask 1 * G 1,mask 0 * G 0]

/-- The indices k,v₁,v₂,v₃,j and the scalar paths ξ ending before v₁,v₂,v₃,j. -/
structure Five where
  u : Split
  ξ : ℕ → ℕ → ℝ

namespace Five

/-- The hypotheses j ∈ 𝒢(y), (7.3)–(7.4) and the scalar conditions of Lemma 7.2. -/
def valid (a : Five) (D : Data) (y C : ℝ) :=
  a.u.valid D y ∧ ∀ i ∈ ({a.u.a,a.u.b,a.u.c,a.u.j} : Finset ℕ),
    scalar D y C a.u i (a.ξ i)

/-- The next v in V ∪ {j} after i, which determines ξᵢ^V. -/
def nextV (a : Five) (v : Fin 5) (i : ℕ) :=
  nxt (insert a.u.j (subsets a.u v)) a.u.j i

/-- The factor multiplying Γ_{i+1}^V to obtain Γᵢ^V in (7.10). -/
def factor (a : Five) (D : Data) (v : Fin 5) (i : ℕ) :=
  if i ∈ subsets a.u v then -(a.ξ (a.nextV v i) i)/(D.b i-1) else 1

/-- Γᵢ with components Γᵢ^V in (7.10). The index l in Lean is i−1. -/
def G (a : Five) (D : Data) (l : Fin 4) : Row := fun v =>
  let x := a.factor D v a.u.a
  let y := a.factor D v a.u.b
  let z := a.factor D v a.u.c
  ![x*(y*z),y*z,z,1] l

/-- The index i−1 of the interval v_{i−1} ≤ u < vᵢ containing the given time u. -/
def phase (a : Five) (i : ℕ) : Fin 4 :=
  if i < a.u.a then 0 else if i < a.u.b then 1 else if i < a.u.c then 2 else 3

/-- h̄ = hⱼ − 1 − (1−hⱼ/κ)P, so that xⱼ = −h̄ Γ₄ by (7.14). -/
def hbar (a : Five) (D : Data) (y : ℝ) := D.b a.u.j-1-(1-D.b a.u.j/D.κ)*P D y

/-- xᵤ with coordinates xᵤ^V from (7.9) and endpoint xⱼ from (7.14). -/
def x (a : Five) (D : Data) (y : ℝ) (i : ℕ) : Row := fun v =>
  if i = a.u.j then -a.hbar D y else a.ξ (a.nextV v i) i * a.G D (a.phase i) v

/-- gᵤ with coordinates gᵤ^V = min{1,(ξᵤ^V−η)⁺} Γᵢ^V after (7.13). -/
def g (a : Five) (D : Data) (y : ℝ) (i : ℕ) : Row := fun v =>
  let j := a.nextV v i
  let η := if j = a.u.j then P D y else 0
  min 1 (max 0 (a.ξ j i-η))*a.G D (a.phase i) v

/-- zᵤ = xᵤ − gᵤ. -/
def z (a : Five) (D : Data) (y : ℝ) (i : ℕ) := a.x D y i - a.g D y i

/-- Starting vector xₖ. -/
def init (a : Five) (D : Data) (y : ℝ) := a.x D y a.u.k

/-- Φ(z) in (C.2), the maximum of zero and the seven affine functions. -/
def phi (a : Five) (D : Data) (y : ℝ) (z : Row) :=
  max 0 (⨆ i : Fin 7, weighted (a.init D y) (dirs (a.G D) i) z -
    P D y * weighted (a.init D y) (a.G D 3) (a.G D 3))

/-- The block 𝓑ⱼ with qᵤ = Φ(zᵤ) in Euclidean coordinates. -/
def block (a : Five) (D : Data) (y : ℝ) : Block :=
  ⟨4,fun i => embed (a.init D y) (a.x D y i),
    fun i => embed (a.init D y) (a.z D y i),fun i => embed (a.init D y) (a.g D y i),
    fun i => a.phi D y (a.z D y i)⟩
end Five

/-- Uniform quantification over j ∈ 𝒢(y) and the paths ξ of Lemma 7.2. -/
def forFive (f : Data → ℝ → Five → Prop) (A : ℝ) :=
  central fun D y => ∀ a : Five, a.valid D y A → f D y a

/-- The identity for θ(j) at the three thresholds in (7.19). -/
def meanThree : Prop := ∀ D y u, Split.valid u D y →
  mean (theta D y u) = theta D y u 0/6+theta D y u 1/2+theta D y u 4/3

/-- 7.3 The lower bound θ(j)−C y^(−6/5) on log(‖xⱼ‖/‖xₖ‖). -/
def FiveGain : Prop := ∀ A > 0, ∃ C > 0, forFive (fun D y a =>
  mean (theta D y a.u) - C*y^((-6:ℝ)/5) ≤ (a.block D y).gain a.u.k a.u.j) A

/-- C.1 The block 𝓑ⱼ and the value of Φ(zᵤ) for k ≤ u < v₃. -/
def DirectionBounds : Prop := ∀ A > 0, ∃ c > 0, forFive (fun D y a =>
  let b := a.block D y
  b.ok D a.u.k a.u.j ∧ ∀ i ∈ Ico a.u.k a.u.c,
    b.q i = ⟪b.g i,b.z i⟫_ℝ - P D y * weighted (a.init D y) (a.G D 3) (a.G D 3) ∧ c ≤ b.q i) A

/-- The two bounds on ⟨g,b⟩ and ⟨z,b⟩ for the following block in Lemma C.2. -/
def entry (D : Data) (y C : ℝ) (j l : ℕ) (b : Block) :=
  ∀ i ∈ Ico j l, ⟪b.g i,b.x j⟫_ℝ ∈ Set.Icc 0 (C*‖b.x j‖^2/X y) ∧
    ⟪b.z i,b.x j⟫_ℝ ∈ Set.Icc 0 (3*D.b j*b.q i + y^(-9:ℤ)*‖b.x j‖^2)

/-- C.2 Compatibility of 𝓑ⱼ with a block satisfying the bounds for C₀. -/
def CompatibilityClaim : Prop := ∀ A > 0, ∀ C₀ ≥ 1, forFive (fun D y a =>
  ∀ l b, Block.ok b D a.u.j l → entry D y C₀ a.u.j l b →
  fits a.u.k a.u.j l (a.block D y) b) A

/-- C.3 The estimates for ⟨g,xₖ⟩ and ⟨z,xₖ⟩, including the inequality for k > 0. -/
def EdgeBounds : Prop := ∀ A > 0, ∃ C > 0, forFive (fun D y a =>
  let b := a.block D y
  let k := a.u.k
  ∀ i ∈ Ico k a.u.j,
    ⟪b.g i,b.x k⟫_ℝ ∈ Set.Icc 0 (C*‖b.x k‖^2/X y) ∧
    ⟪b.z i,b.x k⟫_ℝ ∈ Set.Icc 0 (C*‖b.x k‖^2) ∧
    (0 < k → ⟪b.z i,b.x k⟫_ℝ ≤ 3*D.b k*b.q i)) A

/-- 7.4 The block 𝓑ⱼ and its compatibility with 𝓑_{j′} and the blocks ℒ. -/
def FiveBlockClaim : Prop := ∀ A > 0, ∀ C > 0, forFive (fun D y a =>
  let b := a.block D y
  let j := a.u.j
  let k := a.u.k
  let l := nxt (cuts D y) D.n j
  b.ok D k j ∧ b.small D y k j ∧ (good D y l →
    (∀ a' : Five, a'.valid D y A → a'.u.j = l → fits k j l b (a'.block D y)) ∧
    ∀ v ∈ Ioc j l, X y/rho^2 < D.b v → ∀ t : Block, t.ok D j v →
      firstBounds D y C j v t → fits k j v b t)) A

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

/-- ℝ² for the turning trajectory. -/
abbrev Plane := Space 1

/-- α, angular scale 2π/log Y. -/
def alpha (Y : ℝ) := 2*π/log Y

/-- K, planar convex set in Appendix A. -/
def K (Y : ℝ) := {x : Plane | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧
  (max (x 0-alpha Y) 0)^2+(x 1+alpha Y)^2 ≤ (1+alpha Y)^2}

/-- ḡ, the right endpoint of the circular arc of K. -/
def tip (Y : ℝ) : Plane := WithLp.toLp 2 ![alpha Y+sqrt (1+2*alpha Y),0]

/-- g = Π_K(x), the Euclidean projection onto K. -/
def proj (Y : ℝ) (x g : Plane) := g ∈ K Y ∧ ∀ z ∈ K Y, ‖x-g‖ ≤ ‖x-z‖

/-- ∇f(x) = x/κ + (1−1/κ)g with g = Π_K(x), as in (A.2). -/
def planeGrad (κ : ℝ) (x g : Plane) := (1/κ) • x + (1-1/κ) • g

/-- The positive trajectory xᵢ of (A.5) with gᵢ = Π_K(xᵢ) and x_{j−1} = (1/Y,1). -/
def planeRun (D : Data) (y : ℝ) (k j : ℕ) (x g : ℕ → Plane) :=
  x (j-1) = WithLp.toLp 2 ![1/Y D y,1] ∧
  (∀ i ∈ Ico k j, (∀ a, 0 < x i a) ∧ proj (Y D y) (x i) (g i)) ∧
  ∀ i ∈ Ioo k j, x i = x (i-1) - D.b i • planeGrad D.κ (x (i-1)) (g (i-1))

/-- A.1 The bound ‖xᵢ‖ ≤ √Y when Π_K(xᵢ) ≠ ḡ. -/
def ArcControl : Prop := uniform fun D y => ∀ k j, k < j → j ≤ D.n →
  ∀ x g, planeRun D y k j x g → ∀ i ∈ Ico k j, g i ≠ tip (Y D y) → ‖x i‖ ≤ sqrt (Y D y)

/-- max_{k≤u<j} ∑_{k<i≤u} hᵢ in Lemma A.2. -/
def peak (D : Data) (k j : ℕ) :=
  ⨆ u : ℕ, ⨆ _ : u ∈ Ico k j, ∑ i ∈ Ioc k u, D.b i

/-- A.2 Existence and bounds for xᵢ, gᵢ = Π_K(xᵢ) and zᵢ = xᵢ−gᵢ. -/
def PlaneTrajectory : Prop := ∃ C > 0, uniform fun D y => ∀ k j, k < j → j ≤ D.n →
  ¬long D y (Ioo k j) →
  ∃ x g, planeRun D y k j x g ∧
  (∀ i ∈ Ico k j, (∀ a, 0 ≤ x i a-g i a) ∧ ‖x i-g i‖ ≤ ⟪g i,x i-g i⟫_ℝ ∧
    ‖x i‖ ≤ C*Y D y ∧ x i 1 ≤ C*sqrt (Y D y)) ∧
  ‖x k‖ ≤ (1+C/y+C/Λ D y)*(sqrt (Y D y)+P D y/Λ D y+peak D k j)

/-- A.3 Scalar points and triples ending at xⱼ = ζ with the sign of xₖ independent of ζ. -/
def RampTrajectory : Prop := ∃ c > 0, ∃ C > 0, uniform fun D y => ∀ k j, k < j → j ≤ D.n →
  X y/rho^2 < D.b j → D.b j ≤ Y D y →
  ∃ s : ℝ, ∀ ζ : ℝ, |ζ| ≤ D.b j/4 → ∃ x z g q : ℕ → ℝ,
  let m := mu D y (Ioc k j)
  x j = ζ ∧ (if 0 < x k then (1:ℝ) else if x k < 0 then -1 else 0) = s ∧
  ∀ i ∈ Ico k j, x i = z i+g i ∧
    x (i+1) = (1-D.b (i+1))*g i+(1-D.b (i+1)/D.κ)*z i ∧
    (∀ l ∈ Ico k j, g i*z l ≤ g i*z i-q i+q l) ∧
    c*D.b j*exp (-m) ≤ |x i| ∧ |x i| ≤ C*Y D y*exp m ∧ |g i| ≤ 1 ∧
    c*(D.b j)^2*exp (-2*m)/Y D y ≤ min (q i) (g i*z i-q i) ∧
    ((∀ l ∈ Ioc k j, D.b l < D.κ) → 0 ≤ x i ∧ 0 ≤ z i ∧ 0 ≤ g i)

/-- {j₁,…,jₘ} = {j ∈ T : j ≤ σ and hⱼ ≤ Y}. -/
def kept (D : Data) (y : ℝ) (T : Finset ℕ) (i : ℕ) :=
  T.filter fun j => j ≤ i ∧ D.b j ≤ Y D y

/-- J_{m+1} = (jₘ,σ], with j₀ = 0 when m = 0. -/
def tailSet (D : Data) (y : ℝ) (T : Finset ℕ) (i : ℕ) :=
  Ioc ((kept D y T i).sup id) i

/-- d = ⌈μ(J_{m+1})⌉ if J_{m+1} is long and d = 0 otherwise. -/
def chargeIndex (D : Data) (y : ℝ) (T : Finset ℕ) (i : ℕ) :=
  let J := tailSet D y T i
  if long D y J then ⌈mu D y J⌉₊ else 0

/-- (m,d) in Lemma B.2, the pair determining the blocks on J₁,…,Jₘ. -/
def tag (D : Data) (y : ℝ) (T : Finset ℕ) (i : ℕ) :=
  ((kept D y T i).card, chargeIndex D y T i)

/-- The points xᵢ = ∏_{jₘ<w≤i}(1−h_w/κ) and triples (xᵢ,0,0) on J_{m+1}. -/
def tailBlock (D : Data) (k : ℕ) : Block :=
  let x := fun i => (∏ v ∈ Ioc k i, (1-D.b v/D.κ)) • (WithLp.toLp 2 ![(1:ℝ)] : Space 0)
  ⟨0,x,x,fun _ => 0,fun _ => 0⟩

/-- The choice on J_l of the block of Lemma B.1, 𝓑ⱼ or ℒⱼ in Appendix B. -/
def selectBlock (D : Data) (y : ℝ) (T E : Finset ℕ)
    (L : ℕ → ℕ → Block) (b : ℕ → Block) (B : ℕ → ℕ → ℝ → Block) (i j : ℕ) :=
  let R := kept D y T i
  let k := prev R j
  let u := nxt R D.n j
  let J := Ioc j (if u ∈ R then u else i)
  let A := if u ∈ R then (Λ D y*exp (mu D y J))^6 else exp (chargeIndex D y T i+2)
  if long D y (Ioc k j) ∨ long D y J then B k j A
  else if j ∈ E ∧ 2 ≤ (R.filter (j < ·)).card then b j else L k j

/-- B.2 Compatibility on consecutive nonempty J_l and dependence on σ through (m,d). -/
def BlockSelection : Prop := ∀ C₁ c₁ C A K₀ : ℝ, 0 < C₁ → 0 < c₁ → 0 < C → 0 < A → 0 < K₀ →
  uniform fun D y =>
  ∀ L : ℕ → ℕ → Block, (∀ k j, ordinaryInput D y k j → ordinary D y C₁ c₁ C k j (L k j)) →
  ∀ B : ℕ → ℕ → ℝ → Block, (∀ k j, k < j → j ≤ D.n →
    X y/rho^2 < D.b j → D.b j ≤ Y D y → ∀ a ≥ 1, bad D y K₀ a k j (B k j a)) →
  ∀ T E b, assembly D y C₁ c₁ A T E L b →
  let L' := selectBlock D y T E L b B
  ∀ i ≤ D.n, ∀ j ∈ kept D y T i,
    let R := kept D y T i
    let u := nxt R D.n j
    (u ∈ R → fits (prev R j) j u (L' i j) (L' i u)) ∧
    (u ∉ R → j < i → fits (prev R j) j i (L' i j) (tailBlock D j)) ∧
    ∀ i' ≤ D.n, tag D y T i = tag D y T i' → j ∈ kept D y T i' ∧ L' i j = L' i' j

/-- ‖xᵢ‖/‖x₀‖ for an instance with minimizer zero. -/
def relative {n : ℕ} {κ : ℝ} (h : Fin n → ℝ) (u : Trial 1 (1/κ)) (i : Time n) :=
  ‖iterate h u.g u.x i.val‖ / ‖u.x‖

/-- B.3 Expected logarithmic bound for the choice a(σ) with weights tₐ. -/
def SeveralFunctions : Prop := ∀ κ ≥ (1:ℝ), ∀ n : ℕ, ∀ (h : Fin n → ℝ) (w : Time n → ℝ),
  random κ 1 h w → ∀ m : ℕ, ∀ (z : Fin m → Trial 1 (1/κ)) (t : Fin m → ℝ),
  (∀ a, (z a).o = 0 ∧ (z a).x ≠ 0) → (∀ a, 0 < t a) → (∑ a, t a) ≤ 1 →
  ∀ pick : Time n → Fin m,
    (∃ i, 0 < w i ∧ relative (κ := κ) h (z (pick i)) i = 0) ∨
    expectation w (fun i => log (relative (κ := κ) h (z (pick i)) i)) ≤
      expectation w (fun i => log (1/t (pick i)))/2

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

open Filter
open scoped Topology

/-- γ S_Iʳ − Xʳ log((S_I+P)/hⱼ), the contribution of j to U−F before expectation. -/
def localPotential (z mass step scale : ℝ) :=
  gamma*mass^r-scale^r*log ((mass+z)/step)

/-- Change in U−F for fixed σ when v is removed at y_v = log h_v in (5.3). -/
def jump (D : Data) (v σ : ℕ) :=
  let u := afterCut D v
  let z := P D (log (D.b v))
  let E := fun k j => localPotential z (sumPos D k j) (D.b j) (D.b v)
  (if u ≤ σ then E (before D v) u - E v u else 0) - E (before D v) v

/-- Endpoint estimates for U−F at s and log H in (5.5). -/
def upperEnds : Prop := ∀ ε > (0:ℝ), ∃ s₀ ≥ (1:ℝ), ∀ s ≥ s₀, ∀ B > (0:ℝ),
  ∃ M ≥ (1:ℝ), ∀ D : Data, D.std B M → abundant D M →
  ∃ a : ℝ, Tendsto (fun y => U D y - F D y) (𝓝[<] log D.H) (𝓝 a) ∧
    (p-ε)*D.mass+F D s ≤ a - (U D s-F D s)

/-- The logarithmic bound (6.1) on 𝔼 log(‖x_σ‖/‖x₀‖), including the case of a zero. -/
def logOne : Prop := ∀ κ ≥ (1:ℝ), ∀ n : ℕ, ∀ (h : Fin n → ℝ) (w : Time n → ℝ),
  random κ 1 h w → ∀ u : Trial 1 (1/κ), u.o = 0 → u.x ≠ 0 →
  let m := expectation w (fun i => (relative (κ := κ) h u i)^2)
  m ≤ 1 ∧ ((∃ i, 0 < w i ∧ relative (κ := κ) h u i = 0) ∨
    (expectation w (fun i => log (relative (κ := κ) h u i)) ≤ log m / 2 ∧ log m / 2 ≤ 0))

/-- 1 ≤ WX^(−r)ℰ(y) in (6.4). -/
def oneSmall : Prop := uniform fun D y => 1 ≤ D.mass*(X y)^(-r)*errorTerm D y

/-- Λ^(−r/4) ≤ Cℰ(y) in (6.5). -/
def lambdaSmall : Prop := ∃ C > 0, uniform fun D y => (Λ D y)^(-r/4) ≤ C*errorTerm D y

/-- f(x) defined from Φ by the minimum in (6.7). -/
def envelope {d : ℕ} (κ : ℝ) (φ : Space d → ℝ) (x : Space d) :=
  ‖x‖^2/(2*κ)+(1-1/κ)*(⨅ z, φ z + ‖x-z‖^2/2)

/-- Bounds on Y/κ and Y²/κ in (6.12)–(6.13). -/
def scaleY : Prop := uniform fun D y =>
  Y D y/D.κ ≤ (Λ D y)^(-3:ℤ) ∧ (Y D y)^2/D.κ ≤ P D y/Λ D y

/-- The projection inequality for g = Π_K(x). -/
def projected : Prop := ∀ Y : ℝ, 1 < Y → ∀ x g, proj Y x g →
  (∀ z ∈ K Y, ⟪z,x-g⟫_ℝ ≤ ⟪g,x-g⟫_ℝ) ∧
  ((∀ i, 0 ≤ x i) → (∀ i, 0 ≤ g i ∧ g i ≤ x i) ∧ ‖g‖ ≤ 1+2*alpha Y)

/-- The product ∏_{i<v≤u}(1−h_v/κ)⁻¹ when the projections equal ḡ in (A.7). -/
def backProduct : Prop := ∀ D y k j x g, planeRun D y k j x g →
  ∀ i u, k ≤ i → i ≤ u → u < j → (∀ v ∈ Ico i u, g v = tip (Y D y)) →
  (∀ v ∈ Ioc i u, D.b v ≠ D.κ) → 0 < D.κ →
  let b := ∏ v ∈ Ioc i u, (1-D.b v/D.κ)⁻¹
  x i = b • x u + ((b-1)*(D.κ-1)) • tip (Y D y)

/-- Expansion of F(y−ℓ log ρ) for ℓ ∈ {0,1,2} in (7.23). -/
def levelsF : Prop := central fun D y => ∀ l : ℕ, l ≤ 2 →
  -(2:ℝ)^l*(X y)^(-r)*F D (y-l*log rho) ≤ D.avg fun i =>
  ∑ v ∈ (level D y l).filter (· ≤ i),
    log (D.b v/(sumPos D (prev (level D y l) v) v + P D y/6))

/-- Bound for the expected sum of θ(j) and τⱼ over T_ℓ in (7.22). -/
def oneLevel : Prop := ∃ C₁ > (0:ℝ), ∃ c₁ > (0:ℝ),
  ∀ B > 0, ∃ C > 0, centralAt B fun D y => ∀ u : ℕ → Split,
  (∀ j ∈ better D y, (u j).pivots D y ∧ (u j).j = j) → ∀ l : ℕ, l ≤ 2 →
  let T := partitionCuts D y l
  D.avg (fun i => ∑ j ∈ T.filter (· ≤ i), if j ∈ better D y then mean (theta D y (u j))
    else tau D y C₁ c₁ (prev T j) j) ≤ C*D.mass*(X y)^(-r)*errorTerm D y

/-- The bound in (B.5) for long intervals, steps above Y and μ((0,σ]). -/
def rare : Prop := ∀ B > 0, ∃ C > 0, uniformAt B fun D y => ∀ T, admissibleT D y T →
  D.avg (fun i =>
    let R := kept D y T i
    let m := (R.filter fun j => long D y (Ioc (prev R j) j)).card +
      (if long D y (tailSet D y T i) then 1 else 0) +
      ((Icc 1 i).filter fun j => Y D y < D.b j).card
    m*log (Λ D y)+mu D y (Ioc 0 i)) ≤ C*D.mass*(X y)^(-r)*errorTerm D y

end
end Manuscript

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

/-- The bound in (B.4) combining Θ_l with the sum over J_{m+1}. -/
def allBlocks : Prop := ∀ C₁ c₁ C A K₀ : ℝ, 0 < C₁ → 0 < c₁ → 0 < C → 0 < A → 0 < K₀ →
  uniform fun D y =>
  ∀ L : ℕ → ℕ → Block, (∀ k j, ordinaryInput D y k j → ordinary D y C₁ c₁ C k j (L k j)) →
  ∀ B : ℕ → ℕ → ℝ → Block, (∀ k j, k < j → j ≤ D.n →
    X y/rho^2 < D.b j → D.b j ≤ Y D y → ∀ a ≥ 1, bad D y K₀ a k j (B k j a)) →
  ∀ T E b, assembly D y C₁ c₁ A T E L b →
  let L' := selectBlock D y T E L b B
  D.avg (fun i =>
    (∑ j ∈ kept D y T i, (L' i j).gain (prev (kept D y T i) j) j) +
    ∑ j ∈ tailSet D y T i, log |1-D.b j/D.κ|) ≤
    D.avg (fun i => 1+(chargeIndex D y T i:ℝ)+log ((kept D y T i).card+2))

/-- Existence of the largest positive solution of x−h f′(x) = z in Lemma 7.2. -/
def largestRoot : Prop := ∀ κ η h z : ℝ, 1 ≤ κ → 0 ≤ η → h < κ → 0 < z →
  ∃ x : ℝ, 0 < x ∧ x-h*slope κ η x = z ∧ ∀ u > 0, u-h*slope κ η u = z → u ≤ x

/-- The estimate h ≤ ∫_z^x dt/f′(t) for z = x−h f′(x), including negative h. -/
def signedIntegral : Prop := ∀ κ η h x z : ℝ, 1 ≤ κ → 0 ≤ η → 0 < x → 0 < z →
  z=x-h*slope κ η x → h ≤ ∫ t in z..x, 1/slope κ η t

/-- b − 1 ≤ b log b. -/
def productInequality : Prop := ∀ b > (0:ℝ), b-1 ≤ b*log b

/-- Comparison of the bounds with log(κ/H) and log(k/H) for H < k ≤ κ. -/
def threeMass : Prop := ∀ κ k H : ℝ, 0 < H → H < k → k ≤ κ →
  ∀ a b : ℝ, 0 ≤ a → b ≤ a/log (κ/H) → b ≤ a/log (k/H)

/-- Λ = y⁸ and y³² X ≤ H for 1 ≤ y ≤ t_*. -/
def lambdaStar : Prop := ∀ (D : Data) (t : ℝ), star t D.H → D.H ≤ D.κ →
  ∀ y ∈ Set.Icc 1 t, y^32*X y ≤ D.H ∧ Λ D y = y^8

/-- Monotonicity of P for y ≥ 8. -/
def thresholdSwitch : Prop := ∀ D : Data, 0 < D.κ →
  MonotoneOn (P D) (Set.Ici 8)

/-- The seven leading values of ⟨Γ,Γ₄⟩ in (C.3). -/
def tableIdeal : Prop := ∀ i, weighted (fun _ => 1) (dirs ideal i) (ideal 3) = expectations i

end
end Manuscript
