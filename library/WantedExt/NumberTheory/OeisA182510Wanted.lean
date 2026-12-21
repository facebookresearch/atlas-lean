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
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Bitwise
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Set.Card
public import Batteries.Util.ProofWanted

/-!
# OEIS A182510

Source: https://oeis.org/A182510
Attribution: Alex Ratushnyak (2012).

The comparison of positive and negative terms uses eventual prefix counts.
It does not assume the existence of either natural density.

-/

@[expose] public section
namespace MathlibExt.NumberTheory.OeisA182510Wanted
/-- Integer XOR recurrence with initial values zero and one. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => Int.xor (a (n + 1)) (n + 2 : ℤ) - a n
/-- Exactly eight nonnegative indices of the XOR recurrence have value zero. -/
def exactlyEightZeros : Prop :=
  Set.ncard {n : ℕ | a n = 0} = 8

/-- Exactly eight nonnegative indices of the XOR recurrence have value zero.

Moved from `OpenConjectures/NumberTheory/OeisA182510`. -/
public theorem_wanted exactlyEightZeros_holds : exactlyEightZeros
/-- Eventually, each prefix contains more positive terms than negative terms. -/
def positiveTermsEventuallyPredominate : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop,
    ((Finset.range n).filter (fun k => a k < 0)).card <
      ((Finset.range n).filter (fun k => 0 < a k)).card

/-- Eventually, each prefix contains more positive terms than negative terms.

Moved from `OpenConjectures/NumberTheory/OeisA182510`. -/
public theorem_wanted positiveTermsEventuallyPredominate_holds : positiveTermsEventuallyPredominate

end MathlibExt.NumberTheory.OeisA182510Wanted
