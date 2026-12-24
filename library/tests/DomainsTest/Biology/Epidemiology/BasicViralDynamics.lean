/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.BasicViralDynamics
import Mathlib.Tactic.NormNum

/-!
# Tests for the basic viral dynamics model

The parameters of Figure 2 of Hill, Rosenbloom, Nowak and Siliciano (2018), with all densities
per mL (`λ = 100` cells/µL is `10⁵` cells/mL), give `R₀ = 3`, as the source says, and the
infection-free and infected equilibria of `equilibria_and_treatment_threshold` are equilibria of
`field`.
-/

namespace DomainsTest.Biology.Epidemiology.BasicViralDynamics

open Domains.Biology.Epidemiology.BasicViralDynamics

/-- With `λ = 10⁵`, `d_T = 1/10`, `β = 3 × 10⁻⁷`, `d_I = 1`, `k = 250` and `c = 25`, the
within-host basic reproductive number is `3`. -/
example : R0 (10 ^ 5) (1 / 10) (3 / 10 ^ 7) 1 250 25 = 3 := by
  rw [R0]
  norm_num

/-- For these parameters, `T* = 10⁶ / 3`, `I* = 2 × 10⁵ / 3` and `V* = 2 × 10⁶ / 3` is an
equilibrium. -/
example :
    field (10 ^ 5) (1 / 10) (3 / 10 ^ 7) 1 250 25 ![10 ^ 6 / 3, 2 * 10 ^ 5 / 3, 2 * 10 ^ 6 / 3] =
      0 := by
  rw [field_eq_zero_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- For these parameters, the infection-free state `(λ / d_T, 0, 0) = (10⁶, 0, 0)` is an
equilibrium. -/
example : field (10 ^ 5) (1 / 10) (3 / 10 ^ 7) 1 250 25 ![10 ^ 6, 0, 0] = 0 := by
  rw [field_eq_zero_iff]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

end DomainsTest.Biology.Epidemiology.BasicViralDynamics
