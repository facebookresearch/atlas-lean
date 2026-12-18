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
public import Mathlib.Data.Nat.Prime.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Prime-adjacent squares and pentagonal remainders

Zhi-Wei Sun's Conjecture (i) in OEIS A270966 (2016): every positive integer n is x² + y² + z(3z +
1)/2 with natural x ≤ y, x + 1 or y + 1 prime, and z ∈ ℤ, and only n = 1, 49 and 608 have exactly
one such representation. It is stated here, not assumed or proved.

## Mathematical sources
* https://doi.org/10.1007/s11425-015-4994-4
* https://doi.org/10.4064/aa127-2-1
* https://oeis.org/A270966
* https://oeis.org/A270966/b270966.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A270966_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_270966_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/270966_bc1b8452.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/270966_4778c44e.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/270966_bc1b8452.lean
-/

namespace MathlibExt.NumberTheory.OeisA270966Wanted

open Nat Int Finset

/-- Whether the nonnegative value has an integral generalized pentagonal index. -/
def is_generalized_pentagonal (k : ℕ) : Prop :=
  (Nat.sqrt (24 * k + 1)) ^ 2 = 24 * k + 1

instance (n : ℕ) : Decidable (is_generalized_pentagonal n) := by
  unfold is_generalized_pentagonal
  infer_instance

/-- The number of pairs (x, y) of natural numbers with x ≤ y, x + 1 or y + 1 prime, x² + y² ≤ n, and
n − x² − y² a generalized pentagonal number z(3z + 1)/2, z ∈ ℤ: OEIS A270966's a(n). -/
def primeAdjacentPentagonalRepresentationCount (n : ℕ) : ℕ :=
  Finset.card <|
  (Finset.product (Finset.range (n + 1)) (Finset.range (n + 1))).filter fun xy : ℕ × ℕ =>
    let x := xy.fst
    let y := xy.snd
    let x_sq_y_sq := x * x + y * y
    x_sq_y_sq ≤ n ∧
    x ≤ y ∧
    (Nat.Prime (x + 1) ∨ Nat.Prime (y + 1)) ∧
    is_generalized_pentagonal (n - x_sq_y_sq)

/-- Sun's conjecture (OEIS A270966, Conjecture (i), 2016): every positive integer is x² + y² +
z(3z + 1)/2 with natural x ≤ y, x + 1 or y + 1 prime, and z ∈ ℤ. -/
def primeAdjacentPentagonalUniversality : Prop :=
  ∀ n : ℕ, 0 < n → primeAdjacentPentagonalRepresentationCount n > 0

/-- Sun's conjecture (OEIS A270966, Conjecture (i), 2016): every positive integer is x² + y² +
z(3z + 1)/2 with natural x ≤ y, x + 1 or y + 1 prime, and z ∈ ℤ.

Moved from `OpenConjectures/NumberTheory/OeisA270966`. -/
public theorem_wanted primeAdjacentPentagonalUniversality_holds : primeAdjacentPentagonalUniversality

/-- Sun's conjecture (OEIS A270966, Conjecture (i), 2016): n has exactly one such representation iff
n is 1, 49 or 608. -/
def primeAdjacentPentagonalSingletonClassification : Prop :=
  ∀ n : ℕ, primeAdjacentPentagonalRepresentationCount n = 1 ↔ n = 1 ∨ n = 49 ∨ n = 608

/-- Sun's conjecture (OEIS A270966, Conjecture (i), 2016): n has exactly one such representation iff
n is 1, 49 or 608.

Moved from `OpenConjectures/NumberTheory/OeisA270966`. -/
public theorem_wanted primeAdjacentPentagonalSingletonClassification_holds : primeAdjacentPentagonalSingletonClassification

end MathlibExt.NumberTheory.OeisA270966Wanted
