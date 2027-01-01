/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.MangoldtPhase

open MathlibExt.NumberTheory.SquarefreeBinomial

open Finset Filter
open scoped ArithmeticFunction FourierTransform

example :
    ∀ᶠ R : ℕ in atTop, ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      ‖∑ n ∈ Ioc (R ^ 64) (2 * R ^ 64), (Λ n : ℂ) * 𝐞 ((v : ℝ) / n)‖ ≤
        (↑(R ^ 64) : ℝ) / Real.log R := by
  simpa using mangoldt_phase (by decide : (1 : ℤ) ≠ 0) le_rfl (by decide : 1 ≤ 3)
