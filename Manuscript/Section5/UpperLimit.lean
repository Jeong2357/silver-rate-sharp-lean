-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section4.Layer
import Manuscript.Section5.UpperBase

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

namespace Upper
variable {D : Data} {a b s t B M : ℝ} {S : Finset ℕ} {σ v u j : ℕ}

open Filter Topology
def endpoint (D : Data) (a : ℝ) := D.avg fun σ => pot D (left D σ a) a

lemma leftStable (D : Data) (σ : ℕ) (b : ℝ) :
    ∀ᶠ y in 𝓝[<] b, right D σ y = left D σ b := by
  have hu : ∀ᶠ y in 𝓝[<] b, ∀ i ∈ Icc 1 σ, D.b i < X b → D.b i < X y := by
    apply (eventually_all_finset (Icc 1 σ)).mpr
    intro i _
    by_cases h : D.b i < X b
    · exact ((continuous_exp.continuousWithinAt (s:=Set.Iio b) (x:=b)).eventually
        (lt_mem_nhds h)).mono fun _ ht _ => ht
    exact Eventually.of_forall fun _ hi => (h hi).elim
  filter_upwards [hu,self_mem_nhdsWithin] with y hy hy'
  have hx : X y < X b := exp_lt_exp.mpr hy'
  ext i
  simp only [right,left,mem_filter]
  refine ⟨fun h => ⟨h.1,le_of_not_gt fun ht => (hy i h.1 ht).not_ge h.2.le⟩,
    fun h => ⟨h.1,hx.trans_le h.2⟩⟩

lemma upperLimit (hk : 0 < D.κ) (hb : 0 < b) :
    Tendsto (fun y => U D y-F D y) (𝓝[<] b) (𝓝 (endpoint D b)) := by
  have he (x : ℝ) : U D x-F D x = D.avg (fun i => pot D (right D i x) x) := by
    rw [uEq,fEq,← avgDiff]; simp only [moving,potEq]
  simp_rw [he]
  unfold endpoint Data.avg expectation
  apply tendsto_finsetSum
  intro i _
  apply tendsto_const_nhds.mul
  have hp : ∀ j ∈ left D i.val b, 0 < D.b j :=
    fun j hj => (exp_pos _).trans_le (mem_filter.mp hj).2
  have hc : ContinuousAt (pot D (left D i.val b)) b := by
    have he' : pot D (left D i.val b) = fun y => base D (left D i.val b) -
        variablePart D (left D i.val b) y := funext fun _ => potEq _ _ _
    rw [he']
    exact continuousAt_const.sub (contPart hk hb hp)
  apply hc.continuousWithinAt.tendsto.congr'
  filter_upwards [leftStable D i.val b] with y hy
  simp only [hy]

lemma meanCard (D : Data) (b : ℝ) :
    D.avg (fun i => ((left D i b).card:ℝ)) = N D.h D.w (X b) := by
  unfold Data.avg N expectation
  apply sum_congr rfl
  intro i _
  congr 1
  change ((left D i.val b).card:ℝ) = num ((List.ofFn D.h).take i.val) (X b)
  rw [countEq D _ (Nat.le_of_lt_succ i.isLt)]
  simp only [left,tagCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

lemma terminalBound (hd : D.std B M) (hb : 0 < b) :
    (p*(X b ^ r-P D b ^ r))*N D.h D.w (X b) ≤ endpoint D b := by
  have hw := hd.2.2.2.2.2.1.1
  rw [← meanCard,← avgMul]
  apply avgMono hw
  intro i _
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro j hj
  have hx : 0 < X b := exp_pos _
  have hp := pPos (zero_lt_one.trans hd.1) hb
  have he := oneInterval _ _ _ _ (posSum D (prev (left D i b) j) j) hx (mem_filter.mp hj).2 hp
  exact he.2.trans he.1

end Upper

end
end Manuscript
