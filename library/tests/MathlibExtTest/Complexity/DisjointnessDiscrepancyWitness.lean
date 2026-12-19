/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DisjointnessDiscrepancyWitness

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Convexity Discrepancy

-- In a one-coordinate universe there is no loss from dividing by the dimension.
example (μ : StdSimplex ℝ ((Fin 1 → Bool) × (Fin 1 → Bool))) :
    ∃ i : Fin 1, (∑ z, if disjFn 1 z.1 z.2 then μ.weights z else 0) ≤
      |∑ z, if z.1 i = true ∧ z.2 i = true then
        μ.weights z * bitSign (!(disjFn 1 z.1 z.2)) else 0| := by
  simpa using exists_coordinate_discrepancy (by decide : 0 < 1) μ
