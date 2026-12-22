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

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Set.Card
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Counts of least common multiples of consecutive sequence blocks

Erdős and Szemerédi's question [Er92c]: https://www.erdosproblems.com/873.
The sequence is strictly increasing and positive, indexed from zero here.
The count includes every starting index whose block lcm is strictly below X.
For positive block length the count is finite; the ENat representation also
records the infinite totalized count for length0 and X>1. Length0 therefore
cannot witness the bound. The source states no eventual X qualifier, so the
literal bound for every X>0 is retained. The proposition denotes the affirmative
case of the question without supplying an answer.
Full original bibliography and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15471):

* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/ErdosProblems/873.lean
-/

namespace MathlibExt.NumberTheory.ErdosProblem873Wanted

/-- Number of starting indices whose k-term block least common multiple is below X. -/
noncomputable def blockLcmCount (a : ℕ → ℕ) (X : ℝ) (k : ℕ) : ℕ∞ :=
  {i : ℕ | (Finset.range k).lcm (fun m => a (i + m)) < X}.encard

/-- For every strictly increasing `a : ℕ → ℕ` with `0 < a 0` and every real `ε > 0`, there is `k`
such that, for every real `X > 0`, `blockLcmCount a X k`, the number of `i` with
`lcm (a i, …, a (i + k - 1)) < X`, is less than `X ^ ε`: the affirmative answer to the question of
Erdős and Szemerédi. -/
def block_lcm_count_subpolynomial_bound : Prop :=
  ∀ (a : ℕ → ℕ) (ε : ℝ), 0 < ε → 0 < a 0 → StrictMono a →
    ∃ k : ℕ, ∀ X : ℝ, 0 < X → blockLcmCount a X k < (X ^ ε).toEReal

/-- For every strictly increasing `a : ℕ → ℕ` with `0 < a 0` and every real `ε > 0`, there is `k`
such that, for every real `X > 0`, `blockLcmCount a X k`, the number of `i` with
`lcm (a i, …, a (i + k - 1)) < X`, is less than `X ^ ε`: the affirmative answer to the question of
Erdős and Szemerédi.

Moved from `OpenConjectures/NumberTheory/ErdosProblem873`. -/
public theorem_wanted block_lcm_count_subpolynomial_bound_holds : block_lcm_count_subpolynomial_bound

end MathlibExt.NumberTheory.ErdosProblem873Wanted
