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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# squareLinearFormFourSquareUniversality

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1605.03074
* https://arxiv.org/abs/1701.05868
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A300667
* https://oeis.org/A300667/b300667.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_a300667_conjecture_1_positivity.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/300667_694dfccf.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/300667_694dfccf.lean
-/

namespace MathlibExt.NumberTheory.OeisA300667Wanted

open Nat Int Finset

/-- The count of nonnegative square pairs with the first coordinate at most the second. -/
def count_restricted_two_squares (k : ℕ) : ℕ :=
  Finset.card (Finset.filter (fun p : ℕ × ℕ => p.1 ^ 2 + p.2 ^ 2 = k ∧ p.1 ≤ p.2)
    (Finset.product (Finset.range (sqrt k + 1)) (Finset.range (sqrt k + 1)))
  )

/-- The number of `(x, y, z, w)` in ℕ⁴ with `x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n`, `z ≤ w`, `3 * x` or
`y` a square, and `x + 2 * y` a square (OEIS A300667). -/
def squareLinearFormFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let is_sq (m : ℕ) : Prop := (sqrt m) * (sqrt m) = m
  Finset.sum (Finset.range (sqrt n + 1)) fun x =>
    let n_minus_x2 := n - x^2
    Finset.sum (Finset.range (sqrt n_minus_x2 + 1)) fun y =>
      if is_sq (x + 2 * y) ∧ (is_sq (3 * x) ∨ is_sq y) then
        let k := n_minus_x2 - y^2
        count_restricted_two_squares k
      else 0

/-- The positivity clause of Conjecture 1 in OEIS A300667:
`squareLinearFormFourSquareRepresentationCount n > 0` for every `n`. -/
def squareLinearFormFourSquareUniversality : Prop :=
  ∀ (n : ℕ), squareLinearFormFourSquareRepresentationCount n > 0

/-- The positivity clause of Conjecture 1 in OEIS A300667:
`squareLinearFormFourSquareRepresentationCount n > 0` for every `n`.

Moved from `OpenConjectures/NumberTheory/OeisA300667`. -/
public theorem_wanted squareLinearFormFourSquareUniversality_holds : squareLinearFormFourSquareUniversality

end MathlibExt.NumberTheory.OeisA300667Wanted
