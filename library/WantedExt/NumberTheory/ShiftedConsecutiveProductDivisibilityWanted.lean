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
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Divisibility of consecutive blocks

Erdős and Straus's question: https://www.erdosproblems.com/389; [ErGr80, p.75].
For every n≥1, is there a positive length k such that the product of the first
block divides the immediately following block of equal length? The proposition
denotes the affirmative case and supplies no answer. Empty products at k=0
would make the question vacuous and are excluded.
Original source examples, bibliography and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15471):

* https://github.com/google-deepmind/formal-conjectures/blob/c057e4b79bf5ef7d596d03c8ba12085e7be72f41/FormalConjectures/ErdosProblems/389.lean
-/

namespace MathlibExt.NumberTheory.ShiftedConsecutiveProductDivisibilityWanted

/-- For every `n ≥ 1` there is `k ≥ 1` such that `n (n + 1) ⋯ (n + k - 1)` divides
`(n + k) (n + k + 1) ⋯ (n + 2k - 1)`: the affirmative answer to the question of Erdős and Straus. -/
def adjacent_equal_length_product_divisibility : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
    (∏ i ∈ Finset.range k, (n + i)) ∣ (∏ i ∈ Finset.range k, (n + k + i))

/-- For every `n ≥ 1` there is `k ≥ 1` such that `n (n + 1) ⋯ (n + k - 1)` divides
`(n + k) (n + k + 1) ⋯ (n + 2k - 1)`: the affirmative answer to the question of Erdős and Straus.

Moved from `OpenConjectures/NumberTheory/ShiftedConsecutiveProductDivisibility`. -/
public theorem_wanted adjacent_equal_length_product_divisibility_holds : adjacent_equal_length_product_divisibility

end MathlibExt.NumberTheory.ShiftedConsecutiveProductDivisibilityWanted
