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
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Defs
public import Batteries.Util.ProofWanted

/-!
# OEIS A180017

Source: https://oeis.org/A180017
Attribution: Charles R Greathouse IV (2013); sequence: Reinhard Zumkeller (2010).

-/

@[expose] public section
open Nat
namespace MathlibExt.NumberTheory.OeisA180017Wanted
/-- Subtract the binary digit sum from the ternary digit sum in the integers. -/
def a (n : ℕ) : ℤ :=
  Int.ofNat (Nat.digits 3 n |>.sum) - Int.ofNat (Nat.digits 2 n |>.sum)
/-- The affirmative answer to Charles R Greathouse IV's question (OEIS A180017, 2013): every integer
z equals a n, the ternary digit sum of n minus its binary digit sum, for infinitely many n. -/
def digitSumDifferencesRecur : Prop := ∀ z : ℤ, Set.Infinite { n : ℕ | a n = z }

/-- The affirmative answer to Charles R Greathouse IV's question (OEIS A180017, 2013): every integer
z equals a n, the ternary digit sum of n minus its binary digit sum, for infinitely many n.

Moved from `OpenConjectures/NumberTheory/OeisA180017`. -/
public theorem_wanted digitSumDifferencesRecur_holds : digitSumDifferencesRecur
end MathlibExt.NumberTheory.OeisA180017Wanted
