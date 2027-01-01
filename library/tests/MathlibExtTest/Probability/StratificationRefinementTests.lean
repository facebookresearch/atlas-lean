/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Probability.StratificationRefinement

/-!
# Tests for refining a stratification

* Every stratification refines the one-cell stratification, so its within-stratum variance is at
  most the variance of the function.
* The comparison of the proportional estimators' variances, for a refinement.
-/

namespace MathlibExtTest.Probability.StratificationRefinement

open MeasureTheory ProbabilityTheory MathlibExt.Probability

variable {α J K : Type*} [MeasurableSpace α] [Fintype J] [Fintype K]
variable {μ : Measure α} [IsProbabilityMeasure μ]

/-- The stratification of a probability measure with the whole space as its only cell. -/
def oneCell (μ : Measure α) [IsProbabilityMeasure μ] : Stratification μ Unit where
  cell _ := Set.univ
  measurableSet_cell _ := MeasurableSet.univ
  disjoint i j h := absurd (Subsingleton.elim i j) h
  covers := ae_of_all _ fun _ => Set.mem_iUnion.mpr ⟨(), Set.mem_univ _⟩
  mass_ne_zero _ := by simp

-- The within-stratum variance of any stratification is at most the variance of `f`.
example (S : Stratification μ J) {f : α → ℝ} (hf : MemLp f 2 μ) :
    S.withinVariance f ≤ Var[f; μ] := by
  have h := (Stratification.withinVariance_le_of_refines (oneCell μ) S (fun _ => ())
    (fun _ => Set.subset_univ _) hf).1
  have h1 : (oneCell μ).withinVariance f = Var[f; μ] := by
    simp [Stratification.withinVariance, Stratification.weight, oneCell]
  rwa [h1] at h

-- For a refinement, the finer proportional estimator has no larger variance.
example (S : Stratification μ J) (S' : Stratification μ K) (ρ : K → J)
    (hρ : ∀ k, S'.cell k ⊆ S.cell (ρ k)) {f : α → ℝ} (hf : MemLp f 2 μ) {n : ℕ} {m : J → ℕ}
    {m' : K → ℕ} (hn : 0 < n) (hm : ∀ j, (m j : ℝ) = n * S.weight j)
    (hm' : ∀ k, (m' k : ℝ) = n * S'.weight k) :
    Var[S'.estimator f m'; S'.sampleLaw m'] ≤ Var[S.estimator f m; S.sampleLaw m] :=
  (Stratification.withinVariance_le_of_refines S S' ρ hρ hf).2 hn hm hm'

end MathlibExtTest.Probability.StratificationRefinement
