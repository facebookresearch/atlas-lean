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
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Heptagonal, octagonal and nonagonal representations

Zhi-Wei Sun's Conjecture (i) in OEIS A255916 (2015): every natural number is the sum of a
generalized heptagonal number k(5k − 3)/2 (k ∈ ℤ), an octagonal number x(3x − 2) and a nonagonal
number y(7y − 5)/2 (x, y ∈ ℕ). It is stated here, not assumed or proved.

## Mathematical sources
* https://oeis.org/A255916
* https://oeis.org/A255916/b255916.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_255916_conjecture_i.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/255916_cd3e9066.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/255916_cd3e9066.lean
-/

namespace MathlibExt.NumberTheory.OeisA255916Wanted

open Nat Int Finset

/-- The number of triples (k, x, y), k ∈ ℤ and x, y ∈ ℕ, with k(5k − 3)/2 + x(3x − 2) + y(7y − 5)/2
= n: OEIS A255916's a(n). -/
noncomputable def heptagonalOctagonalNonagonalRepresentationCount (n : ℕ) : ℕ :=
  let generalized_heptagonal_num (k : ℤ) : ℕ :=
    ((5 * k ^ 2 - 3 * k) / 2).toNat
  let octagonal_num (x : ℕ) : ℕ :=
    x * (3 * x - 2)
  let nonagonal_num (y : ℕ) : ℕ :=
    y * (7 * y - 5) / 2
  let N_bound : ℕ := n + 1
  let Z_bound_pos : ℤ := N_bound
  let K_set : Finset ℤ := Finset.Icc (-Z_bound_pos) Z_bound_pos
  let X_set : Finset ℕ := Finset.range N_bound
  let Y_set : Finset ℕ := Finset.range N_bound
  Finset.sum K_set fun k =>
    Finset.sum X_set fun x =>
      Finset.sum Y_set fun y =>
        if generalized_heptagonal_num k + octagonal_num x + nonagonal_num y = n then 1 else 0

/-- Sun's conjecture (OEIS A255916, Conjecture (i), 2015): every natural number is the sum of a
generalized heptagonal number k(5k − 3)/2 (k ∈ ℤ), an octagonal number x(3x − 2) and a nonagonal
number y(7y − 5)/2 (x, y ∈ ℕ). -/
def heptagonalOctagonalNonagonalUniversality : Prop :=
  ∀ n : ℕ, heptagonalOctagonalNonagonalRepresentationCount n > 0

/-- Sun's conjecture (OEIS A255916, Conjecture (i), 2015): every natural number is the sum of a
generalized heptagonal number k(5k − 3)/2 (k ∈ ℤ), an octagonal number x(3x − 2) and a nonagonal
number y(7y − 5)/2 (x, y ∈ ℕ).

Moved from `OpenConjectures/NumberTheory/OeisA255916`. -/
public theorem_wanted heptagonalOctagonalNonagonalUniversality_holds : heptagonalOctagonalNonagonalUniversality


end MathlibExt.NumberTheory.OeisA255916Wanted
