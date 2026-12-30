/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.OptimalSixDivisorSieveWeightsAtPeriod210

import Mathlib

open Finset

example :
    let d : Fin 6 → ℕ := ![1, 2, 3, 5, 6, 7]
    let w (i : Fin 6) : ℝ := ((![(34 : ℤ), -18, -18, -15, 18, -7] i : ℤ) : ℝ) / 34
    let f (n : ℤ) := ∑ i : Fin 6, if (d i : ℤ) ∣ n*(n+2)*(n+6)*(n+8) then w i else 0
    ∀ s : ℤ, (∑ n ∈ range 210, (f (s+n))^2) / 210 = 3/34 :=
  MetaMathlibExt.optimal_six_divisor_sieve_weights_at_period_210.2.2.2.1
