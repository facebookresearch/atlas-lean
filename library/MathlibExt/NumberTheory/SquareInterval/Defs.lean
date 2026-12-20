/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.AlmostPrime

/-!
# Prime cutoffs for the interval sieve

The sieve includes the primes up to and including the cutoff. The real length is kept
separate from the cardinality so that passing to multiples of a prime rescales it exactly.
-/

namespace Nat.SquareInterval

open Finset

noncomputable section

/-- Density of integers coprime to every prime at most `k`. -/
@[expose] public def density (k : ℕ) : ℝ := ∏ p ∈ primesLE k, (1 - 1 / (p : ℝ))

/-- Normalized reciprocal sieve density. -/
@[expose] public def height (k : ℕ) : ℝ := 0.585 / density k

/-- Sum of `log p / (p - 1)` for primes at most `k`. -/
@[expose] public def logMass (k : ℕ) : ℝ := ∑ p ∈ primesLE k, Real.log p / ((p : ℝ) - 1)

/-- The positive integers in `(a, a + h]` having no prime divisor at most `k`. -/
@[expose] public def rough (a h : ℝ) (k : ℕ) : Finset ℕ :=
  (Ioc ⌊a⌋₊ ⌊a + h⌋₊).filter fun m => ∀ p ∈ primesLE k, ¬ p ∣ m

/-- Number of survivors in the interval, as a real number. -/
@[expose] public def num (a h : ℝ) (k : ℕ) : ℝ := (rough a h k).card

/-- Two-sided discrepancy at scale `t` and an upper bound for short intervals. -/
@[expose] public def SieveEstimate (V t H S : ℝ) : Prop :=
  (H * V * (1 - 104 * (t / Real.log H) ^ 4) ≤ S) ∧
  (S ≤ H * V * (1 + 104 * (t / Real.log H) ^ 4)) ∧
  (0.24 * Real.log H ≤ t → Real.log H * S ≤ 5.7 * 0.585 * H)

end

end Nat.SquareInterval
