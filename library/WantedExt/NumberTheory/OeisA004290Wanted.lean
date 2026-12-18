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
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Order.Lattice.Nat
public import Batteries.Util.ProofWanted

/-!
# OEIS A004290

Source: https://oeis.org/A004290
Attribution: David Radcliffe (2025); sequence: David W. Wilson.

The sequence uses positive indices; index zero is an adapter sentinel.
The bound is restricted to positive n and positive k.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA004290Wanted
/-- The least positive multiple of n whose decimal digits are all 0 or 1 (OEIS A004290's a(n)); 0 at
n = 0, where the set is empty. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 }
/-- The affirmative answer to David Radcliffe's question (OEIS A004290, 2025): for every k > 0 and
every n with 0 < n < 10^k − 1, a n < a (10^k − 1). -/
def binaryDigitMultipleBound : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ n : ℕ, 0 < n → n < 10 ^ k - 1 → a n < a (10 ^ k - 1)

/-- The affirmative answer to David Radcliffe's question (OEIS A004290, 2025): for every k > 0 and
every n with 0 < n < 10^k − 1, a n < a (10^k − 1).

Moved from `OpenConjectures/NumberTheory/OeisA004290`. -/
public theorem_wanted binaryDigitMultipleBound_holds : binaryDigitMultipleBound
end MathlibExt.NumberTheory.OeisA004290Wanted
