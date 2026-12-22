/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GreedyEgyptianNull

open MeasureTheory MathlibExt.NumberTheory.EventuallyGreedyEgyptianUnderapproxErdosProblem206Wanted

-- The nullity statement is about the actual eventually-best property, for Lebesgue
-- measure on the positive reals; it is not just the negation of an almost-everywhere claim.
example : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), ¬ HasEventuallyGreedyBestUnderapprox x :=
  Filter.not_frequently.mp eventuallyGreedyOnPositiveMeasure_refuted
