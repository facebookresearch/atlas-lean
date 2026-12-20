/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD
import Mathlib.Tactic.NormNum

/-!
# Tests for the recent effective size from the IBD-shared genome fraction

The threshold probability on the canonical Kingman pair (non-vacuity), the shared fraction and
the estimator at concrete coalescence times, a boundary probe showing why `P(t ≤ T)` needs the law
to have no atom at `T`, and the maximum-likelihood age of a 25 cM segment.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Finset

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD

open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD

/-- On the canonical Kingman pair, at effective size `100` the probability of coalescence within
`10` generations is `1 - exp (-1/10)`. -/
example : (piMeasure 2).real {ω | 100 * (KingmanTimes.ofPi 2).T 2 ω ≤ 10} =
    1 - Real.exp (-(1 / 10)) := by
  rw [measureReal_mul_T_two_le (KingmanTimes.ofPi 2) (by norm_num) (by norm_num)]
  norm_num

/-- The main statement applies to the canonical Kingman pair: its hypotheses are satisfiable. -/
example : (piMeasure 2).real {ω | 100 * (KingmanTimes.ofPi 2).T 2 ω ≤ 10} =
    1 - Real.exp (-10 / 100) :=
  let h := recentEffectiveSize_ibdSharedFraction.{0, 0, 0} (KingmanTimes.ofPi 2)
    (by norm_num : (0 : ℝ) < 100) (by norm_num : (0 : ℝ) < 10)
  h.1.2.1.trans h.1.2.2.1

/-- Coalescence times `1, 5, 2, 7` at four sites. -/
def times : Fin 4 → Unit → ℝ := fun γ _ => ![1, 5, 2, 7] γ

/-- Two of the four sites coalesce before `T = 3`, so the shared fraction is `1 / 2`. -/
example : ibdSharedFraction univ times 3 () = 1 / 2 := by
  rw [ibdSharedFraction, Fin.sum_univ_four]
  norm_num [times, Set.indicator_apply]

/-- Two pairs with shared fractions `1 / 2` and `1 / 4` at `T = 3` (times `1, 5, 2, 7` and
`4, 5, 2, 7`) give `f̄_T = 3 / 8` and `N̂_e = 3 / (3 / 8) = 8`. -/
def pairTimes : Fin 2 → Fin 4 → Unit → ℝ := ![fun γ _ => ![1, 5, 2, 7] γ,
  fun γ _ => ![4, 5, 2, 7] γ]

example : meanIBDSharedFraction univ univ pairTimes 3 () = 3 / 8 := by
  rw [meanIBDSharedFraction, Fin.sum_univ_two, ibdSharedFraction, ibdSharedFraction,
    Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [pairTimes, Set.indicator_apply]

example : recentEffectiveSizeEstimate univ univ pairTimes 3 () = 8 := by
  rw [recentEffectiveSizeEstimate, meanIBDSharedFraction, Fin.sum_univ_two, ibdSharedFraction,
    ibdSharedFraction, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [pairTimes, Set.indicator_apply]

/-- Junk value: when no site of any pair coalesces before `T`, `f̄_T = 0` and Lean's convention
`x / 0 = 0` makes the estimate `0`. -/
example : recentEffectiveSizeEstimate univ univ pairTimes 1 () = 0 := by
  rw [recentEffectiveSizeEstimate, meanIBDSharedFraction, Fin.sum_univ_two, ibdSharedFraction,
    ibdSharedFraction, Fin.sum_univ_four, Fin.sum_univ_four]
  norm_num [pairTimes, Set.indicator_apply]

/-- With exponential coalescence times of mean `N`, the shared fraction is unbiased for
`1 - exp (-T / N)`. Here, on the probability space `(ℝ, Exp(1/2))`, all three sites take the same
coordinate `x`, so the sites need not be independent. -/
example : (expMeasure 2⁻¹)[ibdSharedFraction (univ : Finset (Fin 3)) (fun _ x => x) 1] =
    1 - Real.exp (-1 / 2) := by
  have : IsProbabilityMeasure (expMeasure (2 : ℝ)⁻¹) :=
    isProbabilityMeasure_expMeasure (by norm_num)
  exact integral_ibdSharedFraction_of_hasLaw_expMeasure_inv univ_nonempty (by norm_num)
    (fun _ _ => HasLaw.id) (by norm_num)

/-- Boundary probe: if every coalescence time equals the threshold `T` exactly (a law with an atom
at `T`), no site counts, so `E[f_T] = P(t < T) = 0` while `P(t ≤ T) = 1`. The identity
`E[f_T] = P(t ≤ T)` needs the law to have no atom at `T`. -/
example (T : ℝ) :
    (Measure.dirac (0 : ℝ))[ibdSharedFraction (univ : Finset (Fin 3)) (fun _ _ => T) T] =
      (Measure.dirac T).real (Set.Iio T) ∧
    (Measure.dirac T).real (Set.Iio T) = 0 ∧ (Measure.dirac T).real (Set.Iic T) = 1 := by
  refine ⟨integral_ibdSharedFraction univ_nonempty
    (fun _ _ => hasLaw_dirac_of_ae_eq (ae_of_all _ fun _ => rfl)) T, ?_, ?_⟩
  · simp [measureReal_def]
  · simp [measureReal_def]

/-- A segment of `25` cM (`l = 1/4` Morgan) has maximum-likelihood age `ĝ = 1 / (2 l) = 2`
generations. -/
example : ((2 : ℝ) * (1 / 4))⁻¹ = 2 := by norm_num

example (g : ℝ) : ibdSegmentAgeLikelihood (1 / 4) g ≤ ibdSegmentAgeLikelihood (1 / 4) 2 := by
  have h := ibdSegmentAgeLikelihood_le (l := 1 / 4) (by norm_num) g
  rwa [show ((2 : ℝ) * (1 / 4))⁻¹ = 2 by norm_num] at h

/-- One generation is strictly less likely than two for that segment. -/
example : ibdSegmentAgeLikelihood (1 / 4) 1 < ibdSegmentAgeLikelihood (1 / 4) 2 := by
  have h2 : ((2 : ℝ) * (1 / 4))⁻¹ = 2 := by norm_num
  have hle := ibdSegmentAgeLikelihood_le (l := 1 / 4) (by norm_num) 1
  have hne := (ibdSegmentAgeLikelihood_eq_iff (l := 1 / 4) (g := 1) (by norm_num)).not.2
    (by norm_num)
  rw [h2] at hle hne
  exact lt_of_le_of_ne hle hne

/-- The derivative vanishes at the maximiser: `L'(1 / (2 l)) = 0`. -/
example : HasDerivAt (ibdSegmentAgeLikelihood (1 / 4)) 0 2 := by
  convert hasDerivAt_ibdSegmentAgeLikelihood (1 / 4) 2 using 1
  norm_num

/-- The likelihood is the exponential density with rate `2 g` at the segment length. -/
example : ibdSegmentAgeLikelihood (1 / 4) 2 = exponentialPDFReal 4 (1 / 4) := by
  rw [ibdSegmentAgeLikelihood_eq_exponentialPDFReal (by norm_num)]
  norm_num

end DomainsTest.Biology.PopulationGenetics.Coalescent.RecentEffectiveSizeIBD
