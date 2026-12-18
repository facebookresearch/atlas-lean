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
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Surányi's nontrivial factorial-product conjecture

Source: https://www.erdosproblems.com/373; [Er76d, p.28], [ErGr80, p.70],
[Er97e, p.537]. The source's nontriviality bound is n-1>a≥b≥2. It is written
as a+1<n to avoid natural subtraction. Ordering a≥b fixes the known triple
as (n,a,b)=(10,7,6). The target states uniqueness as set equality, including
the known example. The broader finiteness question is not encoded here.
All original bibliography, mathematical URLs and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15471):

* https://github.com/google-deepmind/formal-conjectures/blob/2c817e975be7a95478b72a8429155ca568e1a3de/FormalConjectures/ErdosProblems/373.lean
* https://users.renyi.hu/~p_erdos/1976-39.pdf
-/

namespace MathlibExt.NumberTheory.SuranyiFactorialEquationWanted

/-- The only triple of natural numbers `(n, a, b)` with `n.factorial = a.factorial * b.factorial`,
`1 < n`, `1 < a`, `1 < b`, `b ≤ a` and `a + 1 < n` (the source's `n - 1 > a ≥ b ≥ 2`) is
`(10, 7, 6)`: Surányi's conjecture that `10! = 7! 6!` is the only nontrivial solution of
`n! = a! b!`. -/
def suranyi_nontrivial_factorial_product_unique : Prop :=
  {(n, a, b) : ℕ × ℕ × ℕ | n.factorial = a.factorial * b.factorial ∧
    1 < n ∧ 1 < a ∧ 1 < b ∧ b ≤ a ∧ a + 1 < n} = {(10, 7, 6)}

/-- The only triple of natural numbers `(n, a, b)` with `n.factorial = a.factorial * b.factorial`,
`1 < n`, `1 < a`, `1 < b`, `b ≤ a` and `a + 1 < n` (the source's `n - 1 > a ≥ b ≥ 2`) is
`(10, 7, 6)`: Surányi's conjecture that `10! = 7! 6!` is the only nontrivial solution of
`n! = a! b!`.

Moved from `OpenConjectures/NumberTheory/SuranyiFactorialEquation`. -/
public theorem_wanted suranyi_nontrivial_factorial_product_unique_holds : suranyi_nontrivial_factorial_product_unique

end MathlibExt.NumberTheory.SuranyiFactorialEquationWanted
