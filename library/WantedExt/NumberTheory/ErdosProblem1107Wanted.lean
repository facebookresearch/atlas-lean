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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.NumberTheory.KFull
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Sums of powerful numbers

Erdős and Ivić's question in the 1986 Oberwolfach problem book [Ob1]: for
r ≥ 2, is every sufficiently large integer a sum of at most r+1 r-powerful
numbers? The proposition denotes the affirmative case of this question; it
supplies no answer and attributes no affirmative belief to the question's authors.

Reference: https://www.erdosproblems.com/1107 (archived page edited 18 November 2025).
[He88] Heath-Brown, D. R., Ternary quadratic forms and sums of three square-full
numbers (1988), settles r=2; that established case is not an open target here.
The full original bibliography and credits are retained in SOURCE-CONTEXT.md.

Powerful numbers use the positive convention of Nat.IsKFull: zero is excluded,
one is allowed. Lists allow repeated summands and have no order restriction.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15468):

* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/1107.lean
-/

namespace MathlibExt.NumberTheory.ErdosProblem1107Wanted

/-- `n` is a sum of at most `r + 1` positive `r`-full numbers, with repetition allowed. -/
def SumOfRPowerful (r n : ℕ) : Prop :=
  ∃ s : List ℕ, s.length ≤ r + 1 ∧ (∀ x ∈ s, Nat.IsKFull r x) ∧ s.sum = n

/-- For every `r ≥ 2`, every sufficiently large natural number is a sum of at most `r + 1` positive
`r`-full numbers (`SumOfRPowerful r n`): the affirmative answer to the question of Erdős and Ivić.
-/
def eventually_sum_of_few_powerful_numbers : Prop :=
  ∀ r ≥ 2, ∀ᶠ n in Filter.atTop, SumOfRPowerful r n

/-- For every `r ≥ 2`, every sufficiently large natural number is a sum of at most `r + 1` positive
`r`-full numbers (`SumOfRPowerful r n`): the affirmative answer to the question of Erdős and Ivić.

Moved from `OpenConjectures/NumberTheory/ErdosProblem1107`. -/
public theorem_wanted eventually_sum_of_few_powerful_numbers_holds : eventually_sum_of_few_powerful_numbers

end MathlibExt.NumberTheory.ErdosProblem1107Wanted
