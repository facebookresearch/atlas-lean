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

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Kurepa's left-factorial conjecture

Đuro Kurepa, On the left factorial function !N, Math. Balkanica 1 (1971),
147–153; https://oeis.org/A003422 (also cited as https://oeis.org/A3422).
Richard K. Guy, Unsolved Problems in Number Theory, B44 “Sums of factorials”,
https://doi.org/10.1007/978-0-387-26677-0.

The prime form is the standard equivalent reduction, whose proof is present
in the pinned original formalization. Neither proposition is assumed or proved
here. The source restricts inputs to n>2; zero, one and two are not targets.
Full original bibliography and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15471):

* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/Paper/Kurepa.lean
-/

namespace MathlibExt.NumberTheory.KurepaWanted

/-- Left factorial: the sum `0! + 1! + … + (n-1)!`, with an empty sum at zero. -/
def leftFactorial (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.range n, Nat.factorial m

/-- Kurepa's conjecture that no natural number greater than two divides its left factorial. -/
def left_factorial_nondivisibility : Prop :=
  ∀ n : ℕ, 2 < n → leftFactorial n % n ≠ 0

/-- Kurepa's conjecture that no natural number greater than two divides its left factorial.

Moved from `OpenConjectures/NumberTheory/Kurepa`. -/
public theorem_wanted left_factorial_nondivisibility_holds : left_factorial_nondivisibility

/-- The equivalent restriction of Kurepa's conjecture to primes greater than two. -/
def prime_left_factorial_nondivisibility : Prop :=
  ∀ p : ℕ, 2 < p → p.Prime → leftFactorial p % p ≠ 0

/-- The equivalent restriction of Kurepa's conjecture to primes greater than two.

Moved from `OpenConjectures/NumberTheory/Kurepa`. -/
public theorem_wanted prime_left_factorial_nondivisibility_holds : prime_left_factorial_nondivisibility

end MathlibExt.NumberTheory.KurepaWanted
