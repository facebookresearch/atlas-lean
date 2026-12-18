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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.Order.Interval.Finset.Basic
public import Batteries.Util.ProofWanted

/-!
# OEIS A185150

Source: https://oeis.org/A185150
Attribution: Zhi-Wei Sun (2012).

-/

@[expose] public section
open Nat Int Finset
namespace MathlibExt.NumberTheory.OeisA185150Wanted
/-- The number of odd primes p with n^2 < p < (n + 1)^2 and Jacobi symbol (n/p) = 1, which at an odd
prime p is the Legendre symbol (OEIS A185150's a(n)). -/
def a (n : ℕ) : ℕ :=
  (Finset.Ioo (n ^ 2) ((n + 1) ^ 2)).filter (fun p : ℕ =>
    p.Prime ∧
    p ≠ 2 ∧
    jacobiSym (n : ℤ) p = 1
  ) |>.card
/-- Zhi-Wei Sun's conjecture (OEIS A185150, 2012): for every n > 0 there is an odd prime p with n^2
< p < (n + 1)^2 and Legendre symbol (n/p) = 1. -/
def quadraticResiduePrimeBetweenSquares : Prop := ∀ (n : ℕ), 0 < n → 0 < a n

/-- Zhi-Wei Sun's conjecture (OEIS A185150, 2012): for every n > 0 there is an odd prime p with n^2
< p < (n + 1)^2 and Legendre symbol (n/p) = 1.

Moved from `OpenConjectures/NumberTheory/OeisA185150`. -/
public theorem_wanted quadraticResiduePrimeBetweenSquares_holds : quadraticResiduePrimeBetweenSquares
end MathlibExt.NumberTheory.OeisA185150Wanted
