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
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted

/-!
# OEIS A119591

Source: https://oeis.org/A119591
Attribution: Eric Chen (2015); sequence: Pierre CAMI.

-/

@[expose] public section
open Nat Set
namespace MathlibExt.NumberTheory.OeisA119591Wanted
/-- For n ≥ 2, the least k > 0 with 2 n^k − 1 prime (OEIS A119591's a(n)); 0 when n < 2 or when
there is no such k. -/
noncomputable def leastPrimeExponent (n : ℕ) : ℕ :=
  if _h : n ≥ 2 then
    let S : Set ℕ := {k : ℕ | 0 < k ∧ Nat.Prime (2 * n ^ k - 1)}
    sInf S
  else
    0
/-- Eric Chen's conjecture (OEIS A119591, 2015): for every n ≥ 2 some k > 0 makes 2 n^k − 1
prime. -/
def powerPrimeExists : Prop := ∀ n : ℕ, n ≥ 2 → ∃ k : ℕ, 0 < k ∧ Nat.Prime (2 * n ^ k - 1)

/-- Eric Chen's conjecture (OEIS A119591, 2015): for every n ≥ 2 some k > 0 makes 2 n^k − 1
prime.

Moved from `OpenConjectures/NumberTheory/OeisA119591`. -/
public theorem_wanted powerPrimeExists_holds : powerPrimeExists
end MathlibExt.NumberTheory.OeisA119591Wanted
