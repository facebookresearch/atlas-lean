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
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Prime-restricted polygonal sums

Zhi-Wei Sun's Conjecture (i) in OEIS A264010 (31 October 2015): every integer n > 2 is x² +
y(y + 1) + z(z + 1)/2 with x, y, z natural, y or y + 1 prime and z or z + 1 prime, and only n = 3,
4, 5, 6, 10, 11, 15, 20, 29 and 1125 have exactly one such representation. It is stated here, not
assumed or proved.

## Mathematical sources
* https://doi.org/10.4064/aa127-2-1
* https://oeis.org/A264010
* https://oeis.org/A264010/b264010.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_264010_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/264010_036e920e.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/264010_036e920e.lean
-/

namespace MathlibExt.NumberTheory.OeisA264010Wanted

open Nat Int Finset

/-- The number of triples (x, y, z) of natural numbers with x² + y(y + 1) + z(z + 1)/2 = n, y or y +
1 prime, and z or z + 1 prime: OEIS A264010's a(n). -/
def squarePronicTriangularPrimeRepresentationCount (n : ℕ) : ℕ :=
  let T (z : ℕ) : ℕ := z * (z + 1) / 2
  let prime_cond (k : ℕ) : Prop := k.Prime ∨ (k + 1).Prime
  let B := 2 * n + 2
  (range B).sum fun x =>
    (range B).sum fun y =>
      (range B).sum fun z =>
        if _h : x * x + y * (y + 1) + T z = n ∧ prime_cond y ∧ prime_cond z then 1 else 0

/-- Sun's conjecture (OEIS A264010, Conjecture (i), 2015): every integer n > 2 is x² + y(y + 1) +
z(z + 1)/2 with x, y, z natural, y or y + 1 prime, and z or z + 1 prime. -/
def primeRestrictedPolygonalUniversality : Prop :=
  ∀ n : ℕ, 2 < n → squarePronicTriangularPrimeRepresentationCount n > 0

/-- Sun's conjecture (OEIS A264010, Conjecture (i), 2015): every integer n > 2 is x² + y(y + 1) +
z(z + 1)/2 with x, y, z natural, y or y + 1 prime, and z or z + 1 prime.

Moved from `OpenConjectures/NumberTheory/OeisA264010`. -/
public theorem_wanted primeRestrictedPolygonalUniversality_holds : primeRestrictedPolygonalUniversality

/-- Sun's conjecture (OEIS A264010, Conjecture (i), 2015): for n > 2, n has exactly one such
representation iff n is 3, 4, 5, 6, 10, 11, 15, 20, 29 or 1125. -/
def primeRestrictedPolygonalSingletonClassification : Prop :=
  ∀ n : ℕ, 2 < n → (squarePronicTriangularPrimeRepresentationCount n = 1 ↔ n ∈ ({3, 4, 5, 6, 10,
  11, 15, 20, 29, 1125} : Finset ℕ))

/-- Sun's conjecture (OEIS A264010, Conjecture (i), 2015): for n > 2, n has exactly one such
representation iff n is 3, 4, 5, 6, 10, 11, 15, 20, 29 or 1125.

Moved from `OpenConjectures/NumberTheory/OeisA264010`. -/
public theorem_wanted primeRestrictedPolygonalSingletonClassification_holds : primeRestrictedPolygonalSingletonClassification

end MathlibExt.NumberTheory.OeisA264010Wanted
