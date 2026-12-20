/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.ChineseRemainderCode
import Mathlib.Data.Fin.VecNotation

/-! # The three-modulus Chinese remainder code -/

open MathlibExt.Combinatorics.Coding.ChineseRemainderCode Finset

private def primes : Fin 3 → ℕ := ![2, 3, 5]
private theorem primes_prime : ∀ i, (primes i).Prime := by decide
private theorem primes_sorted : StrictMono primes := by decide +revert
private abbrev K := messageBound primes (show 2 ≤ 3 by decide)
private abbrev word (m : Fin K) := encode primes primes_prime m
local instance : NeZero K := ⟨by decide⟩

-- Six messages; words 0 and 5 agree only in the largest modulus.
example : K = 6 := by decide
example : hammingDist (word 0) (word 5) = 2 ∧
    (∏ i ∈ univ.filter (fun i ↦ word 0 i ≠ word 5 i), primes i) = 6 := by decide

-- The product bound is strict: the threshold is 30 / 6 = 5.
example {a b : Fin K} (h : a ≠ b) :
    30 < 6 * ∏ i ∈ univ.filter (fun i ↦ word a i ≠ word b i), primes i ∧
    2 ≤ hammingDist (word a) (word b) := by
  have hN : ∏ i, primes i = 30 := by decide
  have hK : messageBound primes (show 2 ≤ 3 by decide) = 6 := by decide
  simpa only [hN, hK] using distance_bounds primes primes_sorted primes_prime (k := 2) (by decide) h
