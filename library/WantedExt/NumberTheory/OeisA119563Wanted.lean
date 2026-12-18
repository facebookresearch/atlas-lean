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
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Batteries.Util.ProofWanted

/-!
# OEIS A119563

Source: https://oeis.org/A119563
Attribution: Cino Hilliard (2006).

-/

@[expose] public section
open Nat
namespace MathlibExt.NumberTheory.OeisA119563Wanted
/-- 2^(2^n) + 2^n − 1, the Fermat number 2^(2^n) + 1 plus the Mersenne number 2^n − 1, minus one
(OEIS A119563). -/
def a (n : ℕ) : ℕ := 2 ^ (2 ^ n) + 2 ^ n - 1
/-- The affirmative answer to the question of OEIS A119563 "Are there infinitely many primes in this
sequence?": 2^(2^n) + 2^n − 1 is prime for infinitely many n. -/
def fermatMersennePrimesInfinite : Prop := {n : ℕ | Nat.Prime (a n)}.Infinite

/-- The affirmative answer to the question of OEIS A119563 "Are there infinitely many primes in this
sequence?": 2^(2^n) + 2^n − 1 is prime for infinitely many n.

Moved from `OpenConjectures/NumberTheory/OeisA119563`. -/
public theorem_wanted fermatMersennePrimesInfinite_holds : fermatMersennePrimesInfinite
end MathlibExt.NumberTheory.OeisA119563Wanted
