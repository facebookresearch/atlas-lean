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
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Batteries.Util.ProofWanted

/-!
# OEIS A087571

Source: https://oeis.org/A087571
Attribution: Amarnath Murthy (2003); corrections: Gabriel Cunningham.

Digit lists use Nat.digits, whose representation of zero is empty.
The search uses k < n, so every concatenated input is positive.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA087571Wanted
/-- Decimal digits of a list of natural numbers, concatenated most significant first. -/
def getAllDigitsMsf (L : List ℕ) : List ℕ :=
  List.flatten (L.map fun k => (Nat.digits 10 k).reverse)
/-- Read a most significant first decimal digit list. -/
def ofDigitsMsf (D : List ℕ) : ℕ :=
  D.foldl (fun acc d => acc * 10 + d) 0
/-- Concatenate n,n-1,...,n-k; the source uses this only for k<n. -/
def concatNum (n : ℕ) (k : ℕ) : ℕ :=
  ofDigitsMsf (getAllDigitsMsf ((List.range (k + 1)).map fun i => n - i))
/-- The least prime among the decimal concatenations of n, n − 1, …, n − k for k < n (OEIS A087571's
a(n)), or 0 if none of them is prime. -/
def a (n : ℕ) : ℕ :=
  match ((List.range n).map (concatNum n)).find? Nat.Prime with
  | some p => p
  | none => 0
/-- Murthy's conjecture (OEIS A087571): for every M there is a composite n > M with a n ≠ 0, that
is, some concatenation n, n − 1, …, n − k with k < n is prime. -/
def compositeConcatenationsUnbounded : Prop :=
  ∀ (M : ℕ), ∃ n > M, 1 < n ∧ ¬ n.Prime ∧ a n ≠ 0

/-- Murthy's conjecture (OEIS A087571): for every M there is a composite n > M with a n ≠ 0, that
is, some concatenation n, n − 1, …, n − k with k < n is prime.

Moved from `OpenConjectures/NumberTheory/OeisA087571`. -/
public theorem_wanted compositeConcatenationsUnbounded_holds : compositeConcatenationsUnbounded
end MathlibExt.NumberTheory.OeisA087571Wanted
