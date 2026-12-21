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
public import Mathlib.Data.Set.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Seventh, quartic, cubic and pentagonal sums

Zhi-Wei Sun's Conjecture (i) in OEIS A271026 (2016): every natural number n is x⁷ + y⁴ + z³ + w(3w +
1)/2 with x, y, z natural and w ∈ ℤ, and n has exactly one such representation iff n lies in
A271026_unique_set. It is stated here, not assumed or proved.

## Mathematical sources
* http://math.scichina.com:8081/sciAe/EN/abstract/abstract517007.shtml
* https://doi.org/10.4064/aa127-2-1
* https://oeis.org/A271026
* https://oeis.org/A271026/b271026.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_271026_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A271026_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/271026_a5dfc857.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/271026_39e664b8.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/271026_a5dfc857.lean
-/

namespace MathlibExt.NumberTheory.OeisA271026Wanted

open Nat Int Finset

/-- Discriminant test for an integral generalized pentagonal remainder. -/
def is_A271026_w_term (R : ℕ) : Bool :=
  (Nat.sqrt (24 * R + 1)) ^ 2 = 24 * R + 1

/-- The number of triples (x, y, z) of natural numbers with x⁷ + y⁴ + z³ ≤ n whose remainder is a
generalized pentagonal number w(3w + 1)/2, w ∈ ℤ: OEIS A271026's a(n). -/
def seventhQuarticCubicPentagonalRepresentationCount (n : ℕ) : ℕ :=
  Finset.sum (Finset.range (n + 1)) fun x =>
  if x^7 > n then 0 else
  Finset.sum (Finset.range (n + 1)) fun y =>
    if x^7 + y^4 > n then 0 else
    Finset.sum (Finset.range (n + 1)) fun z =>
      let S := x^7 + y^4 + z^3
      if S > n then 0 else
      let R := n - S
      if is_A271026_w_term R then 1 else 0

/-- The fifteen singleton-count values in the source mixed-power representation. -/
def A271026_unique_set : Finset ℕ :=
  {0, 47, 61, 62, 112, 175, 448, 573, 714, 1073, 1175, 1839, 2167, 8043, 13844}

/-- Sun's conjecture (OEIS A271026, Conjecture (i), 2016): every natural number is x⁷ + y⁴ + z³ +
w(3w + 1)/2 with x, y, z natural and w ∈ ℤ. -/
def seventhQuarticCubicUniversality : Prop :=
  ∀ n : ℕ, seventhQuarticCubicPentagonalRepresentationCount n > 0

/-- Sun's conjecture (OEIS A271026, Conjecture (i), 2016): every natural number is x⁷ + y⁴ + z³ +
w(3w + 1)/2 with x, y, z natural and w ∈ ℤ.

Moved from `OpenConjectures/NumberTheory/OeisA271026`. -/
public theorem_wanted seventhQuarticCubicUniversality_holds : seventhQuarticCubicUniversality

/-- Sun's conjecture (OEIS A271026, Conjecture (i), 2016): n has exactly one such representation iff
n lies in A271026_unique_set. -/
def seventhQuarticCubicSingletonClassification : Prop :=
  ∀ n : ℕ, seventhQuarticCubicPentagonalRepresentationCount n = 1 ↔ n ∈ A271026_unique_set

/-- Sun's conjecture (OEIS A271026, Conjecture (i), 2016): n has exactly one such representation iff
n lies in A271026_unique_set.

Moved from `OpenConjectures/NumberTheory/OeisA271026`. -/
public theorem_wanted seventhQuarticCubicSingletonClassification_holds : seventhQuarticCubicSingletonClassification

end MathlibExt.NumberTheory.OeisA271026Wanted
