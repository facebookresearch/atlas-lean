/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.CompetitiveExclusionLinearNoise
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Tests for competitive exclusion under linear environmental white noise

The examples apply
`WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted.competitive_exclusion_linear_noise`
to two species competing for one resource with unit resource coefficients and death rates
`2` and `1`. They test the directions `(1, -1)` and `(-1, 1)`, which both orient to
`(1, -1)`. The first example uses zero environmental covariance and gives exclusion rate `-1`.
The second example uses environmental matrix and covariance `!![1, 0; 0, 0]`:
the same directions orient to `(1, -1)`, with corrected drift `3/2`, positive mass `1`,
and exclusion rate `-3/2`. The examples keep the resource and global positive solution
hypotheses as arguments.

## References

A. Hening and D. H. Nguyen, "The competitive exclusion principle in stochastic
environments", Journal of Mathematical Biology 80 (2020), 1323–1351,
https://doi.org/10.1007/s00285-019-01464-y; arXiv:1810.00954v2, Definition 3.1,
equation (4.3), Theorem 4.1, and Appendix A, Theorem A.1.
-/

@[expose] public section

namespace DomainsTest.Biology.Ecology.CompetitiveExclusionLinearNoise

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators NNReal
open WantedExt.Biology.CompetitiveExclusionLinearNoiseWanted

example {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin 2 → ℝ)
    (hBrownian : ∀ i, IsBrownianReal (fun t ω => B t ω i) P)
    (hindependent : iIndepFun (fun i ω => fun t => B t ω i) P)
    (hadapted : Adapted 𝓕 B)
    (hincrements : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (Rbar : Fin 1 → ℝ) (F R : Fin 1 → (Fin 2 → ℝ) → ℝ)
    (hresources : ∀ j x, R j x = Rbar j - F j x)
    (hFnonneg : ∀ j x, x ∈ nonnegativePopulation 2 → 0 ≤ F j x)
    (hFzero : ∀ j, F j 0 = 0)
    (hFunbounded : ∀ j (A : ℝ), ∃ x, x ∈ nonnegativePopulation 2 ∧ A < F j x)
    (hexhaustion : ∀ j, Tendsto (R j) (populationAtInfinity 2) atBot)
    (rmin rmax : ℝ) (hrmin : 0 < rmin)
    (hcomparable : ∀ j,
      (rmin : EReal) ≤ Filter.liminf
        (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal)) (populationAtInfinity 2) ∧
      Filter.liminf (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal))
        (populationAtInfinity 2) ≤ (rmax : EReal))
    (X : (Fin 2 → ℝ) → ℝ≥0 → Ω → Fin 2 → ℝ)
    (hsolution : ∀ x₀, (∀ i, 0 < x₀ i) →
      IsLinearNoiseSolution 2 1 P 𝓕 0 0 B ![2, 1] (fun _ _ => 1) R x₀ (X x₀))
    (reverse : Bool) :
    orientedDirection 2 ![2, 1] 0 (if reverse then ![-1, 1] else ![1, -1]) = ![1, -1] ∧
    ∀ x₀ : Fin 2 → ℝ, (∀ i, 0 < x₀ i) → ∀ᵐ ω ∂P,
      Filter.limsup
        (fun t : ℝ≥0 => ((Real.log (minimumDensity 2 (X x₀ t ω)) / (t : ℝ) : ℝ) : EReal))
        atTop ≤ ((-1 : ℝ) : EReal) := by
  classical
  let c : Fin 2 → ℝ := if reverse then ![-1, 1] else ![1, -1]
  have hc : c ≠ 0 := by
    intro h
    have hzero := congrFun h 0
    cases reverse <;> norm_num [c] at hzero
  have hnull : ∀ j : Fin 1, ∑ i, c i * (1 : ℝ) = 0 := by
    intro j
    cases reverse <;> norm_num [c, Fin.sum_univ_two]
  have hK : 0 < |correctedDrift 2 ![2, 1] 0 c| := by
    cases reverse <;> norm_num [c, correctedDrift, Fin.sum_univ_two]
  have h := competitive_exclusion_linear_noise 2 1 (by norm_num) P 𝓕 0 0
    (by simp) B hBrownian hindependent hadapted hincrements ![2, 1] (fun _ _ => 1)
    (by norm_num) (by simp) Rbar F R hresources hFnonneg hFzero hFunbounded
    hexhaustion rmin rmax hrmin hcomparable c hc hnull hK X hsolution
  have horiented : orientedDirection 2 ![2, 1] 0 c = ![1, -1] := by
    cases reverse <;> norm_num [c, orientedDirection, correctedDrift, Fin.sum_univ_two]
  refine ⟨horiented, ?_⟩
  have hKvalue : |correctedDrift 2 ![2, 1] 0 c| = 1 := by
    cases reverse <;> norm_num [c, correctedDrift, Fin.sum_univ_two]
  have hmass : positiveMass 2 (orientedDirection 2 ![2, 1] 0 c) = 1 := by
    rw [horiented]
    norm_num [positiveMass, Finset.sum_filter, Fin.sum_univ_two]
  simpa only [hKvalue, hmass, div_one] using h.2.2.2

example {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓕 : Filtration ℝ≥0 mΩ)
    (B : ℝ≥0 → Ω → Fin 2 → ℝ)
    (hBrownian : ∀ i, IsBrownianReal (fun t ω => B t ω i) P)
    (hindependent : iIndepFun (fun i ω => fun t => B t ω i) P)
    (hadapted : Adapted 𝓕 B)
    (hincrements : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (𝓕 s) P)
    (Rbar : Fin 1 → ℝ) (F R : Fin 1 → (Fin 2 → ℝ) → ℝ)
    (hresources : ∀ j x, R j x = Rbar j - F j x)
    (hFnonneg : ∀ j x, x ∈ nonnegativePopulation 2 → 0 ≤ F j x)
    (hFzero : ∀ j, F j 0 = 0)
    (hFunbounded : ∀ j (A : ℝ), ∃ x, x ∈ nonnegativePopulation 2 ∧ A < F j x)
    (hexhaustion : ∀ j, Tendsto (R j) (populationAtInfinity 2) atBot)
    (rmin rmax : ℝ) (hrmin : 0 < rmin)
    (hcomparable : ∀ j,
      (rmin : EReal) ≤ Filter.liminf
        (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal)) (populationAtInfinity 2) ∧
      Filter.liminf (fun x => ((|R j x| / |R 0 x| : ℝ) : EReal))
        (populationAtInfinity 2) ≤ (rmax : EReal))
    (X : (Fin 2 → ℝ) → ℝ≥0 → Ω → Fin 2 → ℝ)
    (hsolution : ∀ x₀, (∀ i, 0 < x₀ i) →
      IsLinearNoiseSolution 2 1 P 𝓕 !![1, 0; 0, 0] !![1, 0; 0, 0] B
        ![2, 1] (fun _ _ => 1) R x₀ (X x₀))
    (reverse : Bool) :
    orientedDirection 2 ![2, 1] !![1, 0; 0, 0]
      (if reverse then ![-1, 1] else ![1, -1]) = ![1, -1] ∧
    ∀ x₀ : Fin 2 → ℝ, (∀ i, 0 < x₀ i) → ∀ᵐ ω ∂P,
      Filter.limsup
        (fun t : ℝ≥0 => ((Real.log (minimumDensity 2 (X x₀ t ω)) / (t : ℝ) : ℝ) : EReal))
        atTop ≤ ((-(3 / 2) : ℝ) : EReal) := by
  classical
  let c : Fin 2 → ℝ := if reverse then ![-1, 1] else ![1, -1]
  have hc : c ≠ 0 := by
    intro h
    have hzero := congrFun h 0
    cases reverse <;> norm_num [c] at hzero
  have hnull : ∀ j : Fin 1, ∑ i, c i * (1 : ℝ) = 0 := by
    intro j
    cases reverse <;> norm_num [c, Fin.sum_univ_two]
  have hK : 0 < |correctedDrift 2 ![2, 1] !![1, 0; 0, 0] c| := by
    cases reverse <;> norm_num [c, correctedDrift, Fin.sum_univ_two]
  have h := competitive_exclusion_linear_noise 2 1 (by norm_num) P 𝓕
    !![1, 0; 0, 0] !![1, 0; 0, 0]
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two])
    B hBrownian hindependent hadapted hincrements ![2, 1] (fun _ _ => 1)
    (by norm_num) (by simp) Rbar F R hresources hFnonneg hFzero hFunbounded
    hexhaustion rmin rmax hrmin hcomparable c hc hnull hK X hsolution
  have horiented : orientedDirection 2 ![2, 1] !![1, 0; 0, 0] c = ![1, -1] := by
    cases reverse <;> norm_num [c, orientedDirection, correctedDrift, Fin.sum_univ_two]
  refine ⟨horiented, ?_⟩
  have hKvalue : |correctedDrift 2 ![2, 1] !![1, 0; 0, 0] c| = 3 / 2 := by
    cases reverse <;> norm_num [c, correctedDrift, Fin.sum_univ_two]
  have hmass : positiveMass 2 (orientedDirection 2 ![2, 1] !![1, 0; 0, 0] c) = 1 := by
    rw [horiented]
    norm_num [positiveMass, Finset.sum_filter, Fin.sum_univ_two]
  simpa only [hKvalue, hmass, div_one] using h.2.2.2

end DomainsTest.Biology.Ecology.CompetitiveExclusionLinearNoise
