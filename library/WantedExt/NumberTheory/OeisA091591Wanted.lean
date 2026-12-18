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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

/-!
# OEIS A091591

Source: https://oeis.org/A091591
Attribution: Hugo Pfoertner (2004); implication to Legendre: T. D. Noe (2007).

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA091591Wanted
/-- The number of twin-prime pairs (p, p + 2) with n^2 < p and p + 2 < (n + 1)^2. -/
def a (n : ℕ) : ℕ :=
  (((Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter
    fun p => p.Prime ∧ (p + 2).Prime ∧ p + 2 < (n + 1) ^ 2)).card
/-- The conjecture of OEIS A091591: for every n > 122 there are twin primes p, p + 2 with n^2 < p
and p + 2 < (n + 1)^2. -/
def twinPrimesBetweenSquares : Prop :=
  ∀ n : ℕ, n > 122 → a n > 0

/-- The conjecture of OEIS A091591: for every n > 122 there are twin primes p, p + 2 with n^2 < p
and p + 2 < (n + 1)^2.

Moved from `OpenConjectures/NumberTheory/OeisA091591`. -/
public theorem_wanted twinPrimesBetweenSquares_holds : twinPrimesBetweenSquares
end MathlibExt.NumberTheory.OeisA091591Wanted
