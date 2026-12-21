/-
Copyright 2025 The Formal Conjectures Authors.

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
Meta's notice applies only to the integration and adaptation changes: closed
proposition targets, source-supported domain repairs, names, imports and tests.
The original notices and license terms above retain their original scope.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Euler's sum of powers question above exponent five

Source: https://en.wikipedia.org/wiki/Euler%27s_sum_of_powers_conjecture,
archived revision https://en.wikipedia.org/w/index.php?oldid=1387479255.
The general conjecture has known counterexamples at k=4 and k=5. The source
states the unresolved restriction k≥6, which is the only target here. Summands
are positive integers; repeated values are permitted. The power on the right
is positive automatically because n>1 and all summands are positive.
All original bibliography, mathematical URLs and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15480):

* https://en.wikipedia.org/wiki/Euler's_sum_of_powers_conjecture
* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/Wikipedia/EulerSumOfPowers.lean
-/

namespace MathlibExt.NumberTheory.EulerSumOfPowersWanted

/-- Euler's sum of powers conjecture for exponents k ≥ 6: if n > 1, the naturals a₁, …, aₙ are
positive and a₁ᵏ + ⋯ + aₙᵏ = bᵏ for a natural b, then k ≤ n. -/
def euler_sum_of_like_powers_above_five : Prop :=
  ∀ n k b : ℕ, 1 < n → 5 < k → ∀ a : Fin n → ℕ,
    (∀ i, 0 < a i) → (∑ i, (a i) ^ k = b ^ k) → k ≤ n

/-- Euler's sum of powers conjecture for exponents k ≥ 6: if n > 1, the naturals a₁, …, aₙ are
positive and a₁ᵏ + ⋯ + aₙᵏ = bᵏ for a natural b, then k ≤ n.

Moved from `OpenConjectures/NumberTheory/EulerSumOfPowers`. -/
public theorem_wanted euler_sum_of_like_powers_above_five_holds : euler_sum_of_like_powers_above_five

end MathlibExt.NumberTheory.EulerSumOfPowersWanted
