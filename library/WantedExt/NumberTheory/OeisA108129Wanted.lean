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
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.PNat.Find
public import Mathlib.Data.PNat.Notation
public import Batteries.Util.ProofWanted

/-!
# OEIS A108129

Source: https://oeis.org/A108129
Attribution: Jorge Coveiro (2005); Browkin and Schinzel proved the candidate Riesel number; see
Charles R Greathouse IV (2018).

The equality at index 254602 is the known source facet.
The exclusion of every smaller positive index is the open minimality facet.
Neither facet is asserted here as a proved theorem.

-/

@[expose] public section
open Nat
namespace MathlibExt.NumberTheory.OeisA108129Wanted
open Classical in
/-- `a n` is the least `m ≥ 1` such that `(2 * n - 1) * 2 ^ m - 1` is prime, or `-1` if there is
none (OEIS A108129, offset 1); `a 0 = 0`. -/
noncomputable def a (n : ℕ) : ℤ :=
  if n = 0 then 0
  else
    let k : ℕ := 2 * n - 1
    let P (m : PNat) : Prop := (k * (2 ^ (m : ℕ)) - 1).Prime
    dite (∃ m : PNat, P m)
    (fun h_exists : ∃ m : PNat, P m =>
      let m_min := PNat.find h_exists
      (m_min : ℕ)
    )
    (fun _ : ¬ ∃ m : PNat, P m =>
      (-1 : ℤ)
    )
/-- The conjecture that 509203 = 2 * 254602 - 1 is the smallest Riesel number, the least odd `k`
such that `k * 2 ^ m - 1` is composite for every `m ≥ 1` (OEIS A108129): `a 254602 = -1`, and
`a n ≠ -1` for every `1 ≤ n < 254602`. -/
def smallestRieselIndex : Prop := a 254602 = -1 ∧ (∀ n : ℕ, 1 ≤ n ∧ n < 254602 → a n ≠ -1)

/-- The conjecture that 509203 = 2 * 254602 - 1 is the smallest Riesel number, the least odd `k`
such that `k * 2 ^ m - 1` is composite for every `m ≥ 1` (OEIS A108129): `a 254602 = -1`, and
`a n ≠ -1` for every `1 ≤ n < 254602`.

Moved from `OpenConjectures/NumberTheory/OeisA108129`. -/
public theorem_wanted smallestRieselIndex_holds : smallestRieselIndex
end MathlibExt.NumberTheory.OeisA108129Wanted
