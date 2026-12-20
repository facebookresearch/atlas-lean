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
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Iterate
public import Batteries.Util.ProofWanted

/-!
# OEIS A100800

Source: https://oeis.org/A100800
Attribution: Amarnath Murthy (2004).

-/

@[expose] public section
open Nat Function
namespace MathlibExt.NumberTheory.OeisA100800Wanted
/-- Sum of the decimal digits. -/
def digitSum (n : ℕ) : ℕ :=
  (Nat.digits 10 n).sum
/-- Add the decimal digit sum to the current natural value. -/
def f (n : ℕ) : ℕ := n + digitSum n
open Classical in
/-- First positive iterate divisible by the starting value; zero if none exists. -/
noncomputable def firstDigitSumMultiple (n : ℕ) : ℕ :=
  let P (k : ℕ) : Prop := n ∣ Nat.iterate f (k + 1) n
  dite (∃ k, P k)
    (fun h_exists =>
      let k₀ : ℕ := Nat.find h_exists
      Nat.iterate f (k₀ + 1) n)
    (fun _ => 0)
/-- The conjecture of OEIS A100800 ("No term is zero."): for every n > 0 some iterate f^[j] n with j
≥ 1 is divisible by n, that is, firstDigitSumMultiple n ≠ 0. -/
def digitSumMultipleExists : Prop := ∀ (n : ℕ), n ≠ 0 → firstDigitSumMultiple n ≠ 0

/-- The conjecture of OEIS A100800 ("No term is zero."): for every n > 0 some iterate f^[j] n with j
≥ 1 is divisible by n, that is, firstDigitSumMultiple n ≠ 0.

Moved from `OpenConjectures/NumberTheory/OeisA100800`. -/
public theorem_wanted digitSumMultipleExists_holds : digitSumMultipleExists
end MathlibExt.NumberTheory.OeisA100800Wanted
