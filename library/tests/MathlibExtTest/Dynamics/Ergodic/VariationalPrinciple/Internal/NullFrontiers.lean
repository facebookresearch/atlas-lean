/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.VariationalPrinciple.Internal.NullFrontiers

import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open MathlibExt.Dynamics.Ergodic.VariationalPrinciple.Internal

namespace MathlibExtTest.Dynamics.Ergodic.VariationalPrinciple.Internal.NullFrontiers

-- The unit interval meets the pieces of a partition of `ℝ` in sets of diameter `< 1`, the pieces
-- having frontiers null for a Dirac mass.
example : ∃ (r : ℕ) (ξ : Fin r → Set ℝ), (∀ i, MeasurableSet (ξ i)) ∧
    Pairwise (Function.onFun Disjoint ξ) ∧ (⋃ i, ξ i) = Set.univ ∧
    (∀ i, ∀ z ∈ ξ i ∩ Set.Icc 0 1, ∀ w ∈ ξ i ∩ Set.Icc 0 1, dist z w < 1) ∧
    ∀ i, Measure.dirac (0 : ℝ) (frontier (ξ i)) = 0 :=
  exists_partition_null_frontier_of_isCompact (Measure.dirac (0 : ℝ)) isCompact_Icc one_pos

-- The whole of a compact space is allowed: every finite measure has small partitions with null
-- frontiers.
example (μ : Measure (Set.Icc (0 : ℝ) 1)) [IsFiniteMeasure μ] :
    ∃ (r : ℕ) (ξ : Fin r → Set (Set.Icc (0 : ℝ) 1)), (∀ i, MeasurableSet (ξ i)) ∧
      Pairwise (Function.onFun Disjoint ξ) ∧ (⋃ i, ξ i) = Set.univ ∧
      (∀ i, ∀ z ∈ ξ i, ∀ w ∈ ξ i, dist z w < 1) ∧ ∀ i, μ (frontier (ξ i)) = 0 := by
  simpa using exists_partition_null_frontier_of_isCompact μ isCompact_univ one_pos

end MathlibExtTest.Dynamics.Ergodic.VariationalPrinciple.Internal.NullFrontiers
