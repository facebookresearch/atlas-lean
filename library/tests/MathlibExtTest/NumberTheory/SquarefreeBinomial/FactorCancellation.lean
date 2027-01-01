/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.FactorCancellation

open MathlibExt.NumberTheory.SquarefreeBinomial

open Filter
open scoped FourierTransform

example :
    ∀ᶠ R : ℕ in atTop, ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      FactorCancellation (R ^ 64) (2 * R ^ 32) (Real.log R ^ 10)
        (fun n => 𝐞 (↑(-1 : ℤ) * (v : ℝ) / (n : ℝ) ^ 3)) :=
  phase_cancellation (by decide : (-1 : ℤ) ≠ 0) (by decide) le_rfl
