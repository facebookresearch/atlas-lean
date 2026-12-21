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
Meta's notice applies only to the integration and adaptation changes: closed
proposition targets, source-supported domain repairs, names, imports and tests.
The original notices and license terms above retain their original scope.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Goormaghtigh's repunit conjecture

René Goormaghtigh's conjecture:
https://en.wikipedia.org/wiki/Goormaghtigh_conjecture,
archived revision https://en.wikipedia.org/w/index.php?oldid=1382016315.
The source explicitly identifies the finite geometric series with the fraction
(base^digits-1)/(base-1) for base>1. The sum definition avoids totalized division.
Only 31 and 8191 are proposed to have at least three repunit digits in two
different bases. No ordering convention between the two bases is imposed.
All original bibliography, mathematical URLs and credits: SOURCE-CONTEXT.md.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15480):

* https://github.com/google-deepmind/formal-conjectures/blob/8323e878b83fcd7f4a448256069352a265460d75/FormalConjectures/Wikipedia/Goormaghtigh.lean
* https://math.colgate.edu/~integers/y98/y98.pdf
-/

namespace MathlibExt.NumberTheory.GoormaghtighConjectureWanted

/-- The repunit consisting of `digits` ones in the given base, as a finite geometric sum. -/
def repunit (base digits : ℕ) : ℕ :=
  ∑ i ∈ Finset.range digits, base ^ i

/-- A natural number with at least three repunit digits in two different bases greater than one. -/
def HasTwoNontrivialRepunitRepresentations (N : ℕ) : Prop :=
  ∃ base₁ base₂ digits₁ digits₂ : ℕ,
    2 ≤ base₁ ∧ 2 ≤ base₂ ∧ base₁ ≠ base₂ ∧ 3 ≤ digits₁ ∧ 3 ≤ digits₂ ∧
      repunit base₁ digits₁ = N ∧ repunit base₂ digits₂ = N

/-- Goormaghtigh's conjecture: every natural number that is a repunit with at least three digits in
two different bases greater than one is 31 or 8191. -/
def goormaghtigh_repunit_values : Prop :=
  ∀ N : ℕ, HasTwoNontrivialRepunitRepresentations N → N = 31 ∨ N = 8191

/-- Goormaghtigh's conjecture: every natural number that is a repunit with at least three digits in
two different bases greater than one is 31 or 8191.

Moved from `OpenConjectures/NumberTheory/GoormaghtighConjecture`. -/
public theorem_wanted goormaghtigh_repunit_values_holds : goormaghtigh_repunit_values

end MathlibExt.NumberTheory.GoormaghtighConjectureWanted
