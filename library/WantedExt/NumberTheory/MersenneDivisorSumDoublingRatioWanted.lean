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

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Data.Finset.Interval
public import Mathlib.Basic.Real.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Divisor counts of Mersenne numbers

Source: https://www.erdosproblems.com/893.
[KoLu25] V. Kovač and F. Luca, On the number of divisors of Mersenne numbers,
arXiv:2506.04883 (2025), https://arxiv.org/abs/2506.04883.
The heuristic was also found independently by Stijn Cambie (personal communication).
Original bibliography and credits: SOURCE-CONTEXT.md.

The literal finite-limit question was answered negatively. This is the remaining
question suggested by their theoretical and numerical evidence: does the ratio
tend to infinity? Its affirmative proposition supplies no proof or answer.
For n≥1 the denominator is positive because the k=1 term is tau(1)=1.
At n=0 the sum and totalized ratio are zero, outside the eventual source domain.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15468):

* https://arxiv.org/abs/2506.04883v4
* https://doi.org/10.1515/9783110809794.169
* https://github.com/google-deepmind/formal-conjectures/blob/71d1b446c02a001c3055e59bbe7fd968ac6c97dc/FormalConjectures/ErdosProblems/893.lean
-/

namespace MathlibExt.NumberTheory.MersenneDivisorSumDoublingRatioWanted

/-- Sum of divisor counts of `2 ^ k - 1` for the inclusive range `1 ≤ k ≤ n`. -/
def mersenneDivisorSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, (2 ^ k - 1).divisors.card

/-- The ratio `mersenneDivisorSum (2 * n) / mersenneDivisorSum n`, computed in `ℝ`, tends to `+∞` as
`n → ∞`: the conjecture f(2n)/f(n) → ∞ of Kovač and Luca. -/
def mersenne_divisor_sum_doubling_ratio_tends_to_infinity : Prop :=
  Filter.Tendsto (fun n : ℕ => (mersenneDivisorSum (2 * n) : ℝ) /
    (mersenneDivisorSum n : ℝ)) Filter.atTop Filter.atTop

/-- The ratio `mersenneDivisorSum (2 * n) / mersenneDivisorSum n`, computed in `ℝ`, tends to `+∞` as
`n → ∞`: the conjecture f(2n)/f(n) → ∞ of Kovač and Luca.

Moved from `OpenConjectures/NumberTheory/MersenneDivisorSumDoublingRatio`. -/
public theorem_wanted mersenne_divisor_sum_doubling_ratio_tends_to_infinity_holds : mersenne_divisor_sum_doubling_ratio_tends_to_infinity

end MathlibExt.NumberTheory.MersenneDivisorSumDoublingRatioWanted
