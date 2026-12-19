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
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.Primorial
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Set.Card
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Denominators of Möbius power sums

OEIS A080326 asks whether the denominator reaches the full primorial infinitely
often. The proposition denotes the affirmative case and supplies no answer.
Rational powers at exponentminusone are reciprocals; the sum starts atone.
The source is the archived OEIS entry at its pinned revision. The proposition is
unproved and supplies no proof credit. Source descriptions and citations are newly
written; complete quotation evidence, status qualifications and source hashes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15687):

* https://oeis.org/A080326
* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/80326.lean
-/

namespace MathlibExt.NumberTheory.OeisA80326Wanted

/-- The source rational power k^mu(k), using the three Möbius values. -/
def mobiusPowerTerm (k : ℕ) : ℚ :=
  if ArithmeticFunction.moebius k = 1 then k
  else if ArithmeticFunction.moebius k = 0 then 1 else (1 : ℚ) / k

/-- Reduced denominator of the rational Möbius-power sum over the source interval. -/
def mobiusPowerSumDenominator (n : ℕ) : ℕ :=
  (∑ k ∈ Finset.Icc 1 n, mobiusPowerTerm k).den

/-- For infinitely many n, the reduced denominator of the sum of k^μ(k) over 1 ≤ k ≤ n is the
product of the primes ≤ n: the affirmative answer to the question in OEIS A080326. -/
def mobius_power_sum_full_denominator_infinitely_often : Prop :=
  Set.Infinite {n : ℕ | mobiusPowerSumDenominator n = primorial n}

/-- For infinitely many n, the reduced denominator of the sum of k^μ(k) over 1 ≤ k ≤ n is the
product of the primes ≤ n: the affirmative answer to the question in OEIS A080326.

Moved from `OpenConjectures/NumberTheory/OeisA80326`. -/
public theorem_wanted mobius_power_sum_full_denominator_infinitely_often_holds : mobius_power_sum_full_denominator_infinitely_often

end MathlibExt.NumberTheory.OeisA80326Wanted
