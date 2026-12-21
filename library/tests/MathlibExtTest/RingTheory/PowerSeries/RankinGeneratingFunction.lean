/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.PowerSeries.RankinGeneratingFunction

open PowerSeries

-- `h_2(α, β) = α² + αβ + β²`.
example (α β : ℤ) : completeHomogeneousTwo 2 α β = α ^ 2 + α * β + β ^ 2 := by
  rw [completeHomogeneousTwo_succ, completeHomogeneousTwo_succ, completeHomogeneousTwo_zero]
  ring

-- The generating function over `ℚ`, at `α = 1`, `β = 2`, `γ = 3`, `δ = 5`.
example :
    mk (fun r => completeHomogeneousTwo r (1 : ℚ) 2 * completeHomogeneousTwo r 3 5) *
        ((1 - C (1 * 3) * X) * (1 - C (1 * 5) * X) * (1 - C (2 * 3) * X) * (1 - C (2 * 5) * X)) =
      1 - C (1 * 2 * 3 * 5) * X ^ 2 :=
  mk_completeHomogeneousTwo_mul 1 2 3 5
