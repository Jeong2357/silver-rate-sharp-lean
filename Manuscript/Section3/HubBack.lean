-- SPDX-License-Identifier: GPL-3.0-only
import Manuscript.Section3.Huber

namespace Manuscript
noncomputable section
open Real
open scoped InnerProductSpace
open Finset
open scoped Classical

def hubStep (x b : ℝ) := x-b*min x 1

lemma hubBack (l : List ℝ) :
    ∃ x > 0, x ≤ 1+(l.map (fun b => max b 0)).sum ∧ l.foldl hubStep x = 1 := by
  induction l with
  | nil => exact ⟨1,one_pos,by simp,rfl⟩
  | cons b l ih =>
    obtain ⟨x,hx,hx',he⟩ := ih
    let t := 1+(l.map fun b => max b 0).sum
    let u := t+max b 0
    have ht : 1 ≤ t := le_add_of_nonneg_right (List.sum_nonneg (by
      intro v hv; obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv;exact le_max_right _ _))
    have hu : 1 ≤ u := ht.trans (le_add_of_nonneg_right (le_max_right _ _))
    have hc : Continuous (fun z => hubStep z b) := by unfold hubStep;fun_prop
    have hz : hubStep 0 b = 0 := by simp [hubStep]
    have hv : t ≤ hubStep u b := by
      rw [hubStep,min_eq_right hu,mul_one]
      exact le_sub_iff_add_le.mpr (add_le_add_right (le_max_left _ _) _)
    obtain ⟨z,⟨hz₀,hz'⟩,he'⟩ := intermediate_value_Icc (by linarith : 0 ≤ u) hc.continuousOn
      (show x ∈ Set.Icc (hubStep 0 b) (hubStep u b) from ⟨by linarith,hx'.trans hv⟩)
    change hubStep z b = x at he'
    refine ⟨z,hz₀.lt_of_ne (by intro h;rw [← h,hz] at he';linarith),?_,?_⟩
    · simp only [List.map_cons,List.sum_cons]
      unfold u t at hz';linarith
    rw [List.foldl_cons,he',he]

lemma hubRun (l : List ℝ) (x : ℝ) :
    Reduction.iterate l (hubTrial x).g (hubTrial x).x =
      EuclideanSpace.single 0 (l.foldl hubStep x) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih =>
    have he : (hubTrial x).x-b • (hubTrial x).g (hubTrial x).x =
        (hubTrial (hubStep x b)).x := by
      have aux : (EuclideanSpace.single 0 x : Space 0)-b • (EuclideanSpace.single 0 (min ((EuclideanSpace.single 0 x : Space 0) 0) 1) : Space 0) = (EuclideanSpace.single 0 (hubStep x b) : Space 0) := by
        ext i;fin_cases i;simp [hubStep,PiLp.sub_apply,PiLp.smul_apply]
      exact aux
    rw [Reduction.iterate_cons,he,List.foldl_cons]
    exact ih (hubStep x b)

lemma hubWitness {n : ℕ} (h : Fin (n+1) → ℝ) (hm : 2 ≤ h (Fin.last n)) :
    ENNReal.ofReal (h (Fin.last n)^2/(4*(1+S h)^2)) ≤ R 1 h false := by
  let l := List.ofFn (fun i : Fin n => h i.castSucc)
  let M := h (Fin.last n)
  obtain ⟨x,hx,hx',he⟩ := hubBack l
  have hs : x ≤ 1+S h := by
    have hb : S h = (l.map (fun b => max b 0)).sum + max M 0 := by
      rw [S,← Fin.sum_ofFn,List.ofFn_succ',List.concat_eq_append,List.sum_append]
      simp only [l,List.map_ofFn,List.sum_singleton];rfl
    rw [hb]
    linarith [le_max_right M 0]
  have hf : iterate h (hubTrial x).g (hubTrial x).x (n+1) =
      EuclideanSpace.single 0 (1-M) := by
    rw [iterate,List.take_of_length_le (by simp),List.ofFn_succ',List.concat_eq_append]
    change Reduction.iterate (l++[M]) (hubTrial x).g (hubTrial x).x = _
    rw [hubRun,List.foldl_append,he]
    simp [hubStep]
  have hn : ‖(hubTrial x).x‖ = x := by change ‖(EuclideanSpace.single 0 x : Space 0)‖ = x; simp [abs_of_pos hx]
  have hu : (hubTrial x).x ≠ (hubTrial x).o := norm_ne_zero_iff.mp (by rw [hn];exact hx.ne')
  apply le_trans _ (show ENNReal.ofReal (ratio h (hubTrial x) (n+1)) ≤ R 1 h false from
    le_iSup_of_le _ (le_iSup_of_le hu le_rfl))
  apply ENNReal.ofReal_le_ofReal
  rw [ratio,hf]
  change M^2/(4*(1+S h)^2) ≤ 2*(hub ((EuclideanSpace.single 0 (1-M) : Space 0) 0)-hub 0)/
    (1*‖(hubTrial x).x-0‖^2)
  change 2 ≤ M at hm
  simp [hn,hub,show 1-M ≤ 1 by linarith]
  have hp := sumPositive h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hs 2) (sq_nonneg M)
  have h₂ := mul_le_mul_of_nonneg_right (show M^2 ≤ 4*(1-M)^2 by nlinarith) (sq_nonneg (1+S h))
  linarith

end
end Manuscript
