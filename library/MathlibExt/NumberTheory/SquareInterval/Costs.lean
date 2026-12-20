/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Defs

/-!
# Logarithmic weights in a square interval
-/

namespace Nat.SquareInterval

open Finset

noncomputable section

/-- The primes `k < p ≤ B` satisfying `log p < 0.84 L`. For `L > 0` these are exactly
the primes in this range with positive logarithmic weight. -/
@[expose] public def active (L : ℝ) (k B : ℕ) : Finset ℕ :=
  (primesLE B).filter fun p => k < p ∧ Real.log p < 0.84 * L

/-- The loss at a divisor `p` with log cutoff `0.84 * L`. -/
@[expose] public def wt (L : ℝ) (p : ℕ) : ℝ := 1 - Real.log p / (0.84 * L)

/-- Envelope for the weighted contribution, in units of the sieve density. -/
@[expose] public def env (x : ℝ) : ℝ :=
  if x < 0.45 then (1 - x / 0.95) * (1 + 104 * (0.132 / (1 - x)) ^ 4)
  else (0.7524 / 0.95) * (1 - 0.05 / (1 - x))

end

end Nat.SquareInterval
