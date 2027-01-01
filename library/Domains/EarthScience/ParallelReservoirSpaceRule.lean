/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Space rule for parallel supply reservoirs

The space rule concerns reservoirs that can serve a common demand separately or together.
-/

namespace Domains.EarthScience

/-- **Space rule for parallel supply reservoirs.** At the end of a fixed refill interval,
`unusedCapacity i` is the space left in reservoir `i` and `predictedInflow i` is the inflow
expected before the refill season ends, both real volumes in one common unit. The space-rule
target holds exactly when there are at least two reservoirs, all unused capacities are
nonnegative, all predicted inflows are positive, and the ratio of unused capacity to predicted
inflow is the same for every pair of reservoirs.

Source: [M. O. Onen, *Numerical simulation model of single and multiple reservoir operations*
(§2.2.4, p. 28)][onen2018numerical] (not read; unverified). -/
@[expose] public def ParallelReservoirSpaceRule {n : ℕ}
    (unusedCapacity predictedInflow : Fin n → ℝ) : Prop :=
  2 ≤ n ∧ (∀ i, 0 ≤ unusedCapacity i) ∧ (∀ i, 0 < predictedInflow i) ∧
    ∀ i j, unusedCapacity i / predictedInflow i = unusedCapacity j / predictedInflow j

end Domains.EarthScience
