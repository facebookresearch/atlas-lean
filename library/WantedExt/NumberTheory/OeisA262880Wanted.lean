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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Positive triangular and cubic sums

The eighteen coefficient pairs are literal source data. The triangular index is positive; the
three cubic indices are nonnegative. The unselected second coefficient list and sequence counter
are omitted with dispositions.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://oeis.org/A262880
* https://oeis.org/A262880/b262880.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_262880_conjecture_1.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/262880_c0a0009d.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/262880_c0a0009d.lean
-/

namespace MathlibExt.NumberTheory.OeisA262880Wanted

/-- The eighteen coefficient pairs in the source universal-sum family. -/
def triangularCubicCoefficientPairs : Finset (ℕ × ℕ) :=
  (List.toFinset (
  [ (1, 2), (1, 3), (1, 4), (1, 6),
    (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 20), (2, 21), (2, 34),
    (3, 3), (3, 4), (3, 5), (3, 6),
    (4, 10)
  ]))

/-- For each pair `(b, c)` in `triangularCubicCoefficientPairs`, every positive integer is
`w * (w + 1) / 2 + x ^ 3 + b * y ^ 3 + c * z ^ 3` for some natural numbers `w`, `x`, `y`, `z` with
`0 < w`. -/
def positiveTriangularCubicCoefficientUniversality : Prop :=
  ∀ n : ℕ, 0 < n → ∀ p : ℕ × ℕ, p ∈ triangularCubicCoefficientPairs →
    ∃ w x y z : ℕ, 0 < w ∧
      n = (w + 1).choose 2 + x ^ 3 + p.1 * y ^ 3 + p.2 * z ^ 3

/-- For each pair `(b, c)` in `triangularCubicCoefficientPairs`, every positive integer is
`w * (w + 1) / 2 + x ^ 3 + b * y ^ 3 + c * z ^ 3` for some natural numbers `w`, `x`, `y`, `z` with
`0 < w`.

Moved from `OpenConjectures/NumberTheory/OeisA262880`. -/
public theorem_wanted positiveTriangularCubicCoefficientUniversality_holds : positiveTriangularCubicCoefficientUniversality

end MathlibExt.NumberTheory.OeisA262880Wanted
