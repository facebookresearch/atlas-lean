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
public import Batteries.Util.ProofWanted

/-!
# OEIS A102847

Source: https://oeis.org/A102847
Attribution: Miklos Kristof and Jonathan Vos Post (2005).

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA102847Wanted
/-- Start at one, then square the preceding term and add two. -/
def a : ℕ → ℕ
| 0     => 1
| n + 1 => (a n) ^ 2 + 2
/-- The open question of whether a prime term occurs after index four, represented by its
affirmative proposition. -/
def primeAfterFourth : Prop := ∃ n : ℕ, 4 < n ∧ Nat.Prime (a n)

/-- The open question of whether a prime term occurs after index four, represented by its
affirmative proposition.

Moved from `OpenConjectures/NumberTheory/OeisA102847`. -/
public theorem_wanted primeAfterFourth_holds : primeAfterFourth
end MathlibExt.NumberTheory.OeisA102847Wanted
