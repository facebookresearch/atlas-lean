/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefreeBinomial.PrimePhase

open MathlibExt.NumberTheory.SquarefreeBinomial

open Filter
open scoped FourierTransform

example {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ v : ℕ, (R ^ 64) ^ 4 ≤ v → v ≤ (R ^ 64) ^ 70 →
      ‖∑ p ∈ primeBlock (R ^ 64), (𝐞 ((v : ℝ) / (p : ℝ) ^ 2) : ℂ)‖ ≤
        ε * (primeBlock (R ^ 64)).card := by
  simpa using prime_phase (by decide : (1 : ℤ) ≠ 0) (by decide : 1 ≤ 2) (by decide) hε
