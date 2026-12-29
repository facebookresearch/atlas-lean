/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SignChangesInDistinctPartCycleWeightsWithAndWithoutSingletons

import Mathlib

open Finset MetaMathlibExt

example :
    let p : Polynomial ℚ := ∏ k ∈ range 95,
      (1 + Polynomial.X ^ (k + 2) * Polynomial.C (((-1 : ℚ) ^ (k + 1)) / (k + 2 : ℕ)))
    0 < ((1 + Polynomial.X) * p).coeff 15 :=
  ((sign_changes_in_distinct_part_cycle_weights_with_and_without_singletons.1
    true 15 (by decide) (by decide)).2.1).mpr (by decide)
