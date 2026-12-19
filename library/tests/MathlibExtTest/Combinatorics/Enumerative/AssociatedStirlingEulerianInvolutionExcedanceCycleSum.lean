/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionExcedanceCycleSum

/-!
# Tests for the involution weight formulas

The even and odd cases give the weight polynomials on four and five points.

Source: Imboa-Navalona Manjaka Rakotoson and Fanja Rakotondrajao, *Associated
Stirling Eulerian Numbers and Their q-Analogues*, Journal of Integer Sequences 28
(2025), Article 25.5.7, Corollary 40 (`jis-2025-25.5.7-cor-40`).
-/

namespace MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionExcedanceCycleSum

open MetaMathlibExt

example (x q : ℚ) :
    (∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 4),
      x ^ excedanceCount 4 σ * q ^ cycleQuotientCount σ) =
        q ^ 4 + 6 * x * q ^ 3 + 3 * x ^ 2 * q ^ 2 := by
  have h := (involution_excedance_cycle_sum x q 2).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 1
  ring

example (x q : ℚ) :
    (∑ σ ∈ Finset.univ.filter (IsRMinusAssociatedCyclePerm 2 5),
      x ^ excedanceCount 5 σ * q ^ cycleQuotientCount σ) =
        q ^ 5 + 10 * x * q ^ 4 + 15 * x ^ 2 * q ^ 3 := by
  have h := (involution_excedance_cycle_sum x q 2).2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  convert h using 1
  ring

end MathlibExtTest.Combinatorics.Enumerative.AssociatedStirlingEulerianInvolutionExcedanceCycleSum
