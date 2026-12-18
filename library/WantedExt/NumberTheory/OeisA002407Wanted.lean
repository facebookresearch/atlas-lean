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
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Batteries.Util.ProofWanted

/-!
# OEIS A002407

Source: https://oeis.org/A002407
Attribution: N. J. A. Sloane (2020).

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA002407Wanted
/-- Membership in the Cuban primes: a prime difference of consecutive positive cubes. -/
def IsCubanPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k > 0, p + k ^ 3 = (k + 1) ^ 3
/-- The conjecture that there are infinitely many Cuban primes, primes p with p + k^3 = (k + 1)^3
for some k > 0 (OEIS A002407: "This sequence is believed to be infinite."). -/
def cubanPrimesInfinite : Prop :=
  {p : ℕ | IsCubanPrime p}.Infinite

/-- The conjecture that there are infinitely many Cuban primes, primes p with p + k^3 = (k + 1)^3
for some k > 0 (OEIS A002407: "This sequence is believed to be infinite.").

Moved from `OpenConjectures/NumberTheory/OeisA002407`. -/
public theorem_wanted cubanPrimesInfinite_holds : cubanPrimesInfinite
end MathlibExt.NumberTheory.OeisA002407Wanted
