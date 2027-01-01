/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.GaltonWatsonImmigrationCoalescence

/-!
# Checks for coalescence in a population with immigration

The finite examples check sibling pairs, distinct immigrant roots, and the empty population.
For `s > 0` and a shape-one Poisson family measure with intensity `familyIntensity s 1`, the
expected sum of squared shares is `1 / 2`; averaging over two mutually independent exponential
sizes of rate `2 / s` in the inner expectation gives `5 / 12` after adding those families.
-/

namespace DomainsTest.Biology.GaltonWatsonImmigrationCoalescence

open WantedExt.Biology.GaltonWatsonImmigrationCoalescenceWanted

private def child (founder index : ℕ) : Individual := ⟨0, founder, [index]⟩

-- Distinct pairs: two siblings and an unrelated child yield two successes in six draws.
example : pairFraction {child 0 0, child 0 1, child 1 0}
    (fun x => ((0 : ℕ) : ℕ∞) ≤ x ∧ x < ((1 : ℕ) : ℕ∞)) = 1 / 3 := by
  classical
  rw [pairFraction_eq_sum_families _ (Nat.zero_le 1)]
  · norm_num [cutAncestor, child, Finset.filter_insert, Finset.filter_singleton, Finset.sum_insert]
  · simp [birthGeneration, child]

-- Even simultaneous immigrants are distinct roots.
example : coalescenceGeneration {child 0 0, child 1 0} = ⊤ := by
  classical
  simp [coalescenceGeneration, ancestors, child]
  grind

example : oldestImmigration ∅ = ⊤ := by simp [oldestImmigration]

open MeasureTheory ProbabilityTheory

-- When the count is zero, the inner exponential sample contributes nothing, even pathwise.
example {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (ω : ℕ → Θ → ℝ) (μ : Measure ℝ) : phi Q ω 0 μ = poissonFamilyRatio μ := by
  simp [phi, poissonFamilyRatio]

-- For shape one the unaugmented mean is 1/2, but two added families change it to 5/12.
example {Θ : Type*} [MeasurableSpace Θ] {Q : Measure Θ} [IsProbabilityMeasure Q]
    {ω : ℕ → Θ → ℝ} {W : Θ → Measure ℝ} {s : ℝ} (hs : 0 < s)
    (hW : IsFamilyPoissonMeasure Q W (familyIntensity s 1))
    (hω : ∀ i, HasLaw (ω i) (expMeasure (2 / s)) Q) (hi : iIndepFun ω Q) :
    (∫ x, poissonFamilyRatio (W x) ∂Q) = 1 / 2 ∧ (∫ x, phi Q ω 2 (W x) ∂Q) = 5 / 12 := by
  rw [integral_poissonFamilyRatio hs zero_lt_one hW, integral_phi_count hs zero_lt_one hW hω hi]
  norm_num

end DomainsTest.Biology.GaltonWatsonImmigrationCoalescence
