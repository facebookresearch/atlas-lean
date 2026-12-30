/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationGenetics.AncestralJumpRates

open WantedExt.Biology.KilledAncestralSelectionGraphWanted
open scoped NNReal ENNReal

example (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) :
    jumpRate σ ϑ ν (some 0) (some 0) = 0 :=
  (absorbing_rates σ ϑ ν _).1

example (ν : Fin 2 → ℝ≥0) : totalRate 0 0 ν 1 = 0 := by simp [totalRate_eq]

example (ν : Fin 2 → ℝ≥0) : jumpRate 0 0 ν (some 3) (some 2) = 3 := by
  simpa [Nat.choose] using (jump_rates 0 0 ν 3).2.1

example : totalRate 0 1 ![0, 1] 2 = 3 := by
  norm_num [totalRate_eq, Nat.choose]
