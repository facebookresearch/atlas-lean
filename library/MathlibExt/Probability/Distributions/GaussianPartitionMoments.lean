/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/GaussianPropeller.lean` (`openai/math`, OpenAI):
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream source file supplies no separate copyright notice or author list.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# First moments of Gaussian partitions

A partition of standard Gaussian space covers almost every point exactly once. Its energy sums
the squared norms of its parts' unnormalized first moments; parts of zero mass do not require
any special convention.

## References

* S. Khot and A. Naor, *Approximate Kernel Clustering*, Mathematika 55 (2009), 129–165,
  https://doi.org/10.1112/S002557930000098X (the Gaussian partition functional and propeller
  conjecture).
* S. Heilman, A. Jagannath, and A. Naor, *Solution of the Propeller Conjecture in ℝ³*,
  Discrete & Computational Geometry 50 (2013), 263–305,
  https://doi.org/10.1007/s00454-013-9530-0. This module defines the functional but does not
  formalize the optimization result.

The mathematical model follows `lean/ComparatorChallenges/GaussianPropeller.lean` in `openai/math`
(Apache License 2.0), at revision `3344da59991ed94f9ba711217b29c1d760badfa6`, lines 10–21.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace MetaMathlibExt

variable {d k l : ℕ}

/-- A partition of standard Gaussian space `ℝ^d` consists of `k` measurable sets labelled by
`Fin k`. Almost every point for standard Gaussian measure belongs to exactly one part.
Parts may be empty.

Source: OpenAI, [Gaussian propeller comparator, `IsPartition`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianPropeller.lean#L14-L15). -/
def IsStdGaussianPartition (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ i, MeasurableSet (parts i)) ∧
    ∀ᵐ x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), ∃! i : Fin k, x ∈ parts i

/-- The unnormalized first moment of a part, integrating the position vector against standard
Gaussian measure restricted to that part.

Source: OpenAI, [Gaussian propeller comparator, `centroid`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianPropeller.lean#L17-L18). -/
noncomputable def stdGaussianFirstMoment (part : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) :=
  ∫ x in part, x ∂(stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- The energy of a family of `k` subsets of `ℝ^d` labelled by `Fin k`: the sum of the squared
norms of their unnormalized first moments for standard Gaussian measure, without dividing by the
mass of any part.

Source: OpenAI, [Gaussian propeller comparator, `value`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/GaussianPropeller.lean#L20-L21). -/
noncomputable def stdGaussianPartitionEnergy (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ i, ‖stdGaussianFirstMoment (parts i)‖ ^ 2

/-- An empty part has zero first moment.

Source: derived here. -/
@[simp] theorem stdGaussianFirstMoment_empty :
    stdGaussianFirstMoment (∅ : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [stdGaussianFirstMoment]

/-- The Gaussian partition energy is nonnegative, even without the partition hypothesis.

Source: derived here. -/
theorem stdGaussianPartitionEnergy_nonneg (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ stdGaussianPartitionEnergy parts := by
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Gaussian partition energy vanishes exactly when every part has zero first moment.

Source: derived here. -/
theorem stdGaussianPartitionEnergy_eq_zero_iff (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    stdGaussianPartitionEnergy parts = 0 ↔ ∀ i, stdGaussianFirstMoment (parts i) = 0 := by
  rw [stdGaussianPartitionEnergy, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp

/-- Relabeling the parts by an equivalence preserves the Gaussian partition energy.

Source: derived here. -/
theorem stdGaussianPartitionEnergy_reindex (e : Fin l ≃ Fin k)
    (parts : Fin k → Set (EuclideanSpace ℝ (Fin d))) :
    stdGaussianPartitionEnergy (parts ∘ e) = stdGaussianPartitionEnergy parts := by
  exact e.sum_comp fun i ↦ ‖stdGaussianFirstMoment (parts i)‖ ^ 2

end MetaMathlibExt
