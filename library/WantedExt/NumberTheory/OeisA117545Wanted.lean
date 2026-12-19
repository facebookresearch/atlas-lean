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
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Defs
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Batteries.Util.ProofWanted

/-!
# OEIS A117545

Source: https://oeis.org/A117545
Attribution: T. D. Noe (2006).

The source asks "Is a(n) defined for all n?" (%C) without proposing an answer.
`cyclotomicPrimeValueExists` selects the affirmative answer; no answer is proved or asserted true
here.

The source starts at positive n; zero is excluded from the target.
The least-index adapter returns zero if no admissible index exists.

-/

@[expose] public section
open Polynomial Int Set
namespace MathlibExt.NumberTheory.OeisA117545Wanted
/-- Least admissible positive cyclotomic index, with zero denoting an empty admissible set. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { k : ℕ | 0 < k ∧ (Polynomial.eval (n : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs.Prime }
/-- Chosen affirmative answer to the source's question whether a(n) is defined for all n: every
positive integer n has a positive cyclotomic index k with |Φ_k(n)| prime. -/
def cyclotomicPrimeValueExists : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k : ℕ, 0 < k ∧
    (Polynomial.eval (n : ℤ) (Polynomial.cyclotomic k ℤ)).natAbs.Prime

/-- Chosen affirmative answer to the source's question whether a(n) is defined for all n: every
positive integer n has a positive cyclotomic index k with |Φ_k(n)| prime.

Moved from `OpenConjectures/NumberTheory/OeisA117545`. -/
public theorem_wanted cyclotomicPrimeValueExists_holds : cyclotomicPrimeValueExists
end MathlibExt.NumberTheory.OeisA117545Wanted
