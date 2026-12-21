/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice covers integration and adaptation changes.
Upstream portions retain the notices and license terms above.
-/

module
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Set.Card
public import Batteries.Util.ProofWanted

/-!
# OEIS A105210

Source: https://oeis.org/A105210
Attribution: R. K. Guy (2005), reporting R. Cormier and J. L. Selfridge; calculations also
attributed to C. W. Trigg and C. C. Oursler. Mathematical Magazine 48 (1975), 301; Doug Engel,
Problem 886, Mathematical Magazine 48 (1975), 57-58.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA105210Wanted
/-- Sum distinct prime divisors strictly smaller than the argument. -/
def sumRelevantPrimeFactors (n : ℕ) : ℕ :=
  (Nat.primeFactors n).sum (fun p => if p < n then p else 0)
/-- The one-based prime-factor orbit starting at 393, with an unused zero-index value of zero. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 393
  | n + 2 =>
    let aPrev := a (n + 1)
    aPrev + 1 + sumRelevantPrimeFactors aPrev
termination_by n => n
/-- Add one and the sum of distinct proper prime divisors. -/
def nextTermFn (n : ℕ) : ℕ :=
  n + 1 + sumRelevantPrimeFactors n
/-- One-based orbit with the indicated initial value; index zero is a sentinel. -/
def sequenceStartingAt (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => k
  | n + 1 => nextTermFn (sequenceStartingAt k n)
termination_by n => n
/-- Values at positive indices in the indicated orbit; the sentinel is excluded. -/
def sequenceSet (k : ℕ) : Set ℕ :=
  { m | ∃ n : ℕ, 1 ≤ n ∧ sequenceStartingAt k n = m }
/-- The five specified starts have pairwise disjoint sets of orbit values. -/
def fiveOrbitsDisjoint : Prop :=
  ∀ j k : ℕ,
    j ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
    k ∈ ({1, 393, 412, 668, 932} : Set ℕ) →
    j ≠ k →
    sequenceSet j ∩ sequenceSet k = ∅

/-- The five specified starts have pairwise disjoint sets of orbit values.

Moved from `OpenConjectures/NumberTheory/OeisA105210`. -/
public theorem_wanted fiveOrbitsDisjoint_holds : fiveOrbitsDisjoint

end MathlibExt.NumberTheory.OeisA105210Wanted
