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
Meta's notice covers integration and adaptation changes only.
The original upstream code retains its notices and license terms.
Mathematical-source prose is comparison evidence kept separately.
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# squareDyadicFourSquareExceptionalUniversality

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A275471
* https://oeis.org/A275471/b275471.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_a275471_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/275471_1de6d053.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/275471_1de6d053.lean
-/

namespace MathlibExt.NumberTheory.OeisA275471Wanted

open Nat Int Finset

/-- The number of `(k, x, y, z)` in ℕ⁴ with `n = 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2`, `x ≤ y` and
`x % 2 = y % 2` (OEIS A275471). -/
def squareDyadicFourSquareRepresentationCount (n : ℕ) : ℕ :=
  (Finset.range (n + 1)).sum fun k =>
    (Finset.range (n.sqrt + 1)).sum fun x =>
      (Finset.range (n.sqrt + 1)).sum fun y =>
        let term_inner := 1 + x^2 + y^2
        let term_outer := 4^k * term_inner
        if x ≤ y ∧ x % 2 = y % 2 ∧ term_outer ≤ n then
          let R : ℕ := n - term_outer
          if R.sqrt * R.sqrt = R then 1 else 0
        else 0

/-- Sun's conjecture in OEIS A275471: for every `n > 0`,
`squareDyadicFourSquareRepresentationCount n > 0` if and only if `n ≠ 449`. -/
def squareDyadicFourSquareExceptionalUniversality : Prop :=
  ∀ n : ℕ, n > 0 → (squareDyadicFourSquareRepresentationCount n > 0 ↔ n ≠ 449)

/-- Sun's conjecture in OEIS A275471: for every `n > 0`,
`squareDyadicFourSquareRepresentationCount n > 0` if and only if `n ≠ 449`.

Moved from `OpenConjectures/NumberTheory/OeisA275471`. -/
public theorem_wanted squareDyadicFourSquareExceptionalUniversality_holds : squareDyadicFourSquareExceptionalUniversality

end MathlibExt.NumberTheory.OeisA275471Wanted
