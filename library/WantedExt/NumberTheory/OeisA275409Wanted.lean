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
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Four-square counts with a square linear form

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A275409
* https://oeis.org/A275409/b275409.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_275409_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/275409_8110954d.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/275409_8110954d.lean
-/

namespace MathlibExt.NumberTheory.OeisA275409Wanted

open Nat Int Finset

/-- The number of `(w, x, y, z)` in ℕ⁴ with `2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = n` and
`w + x + 2 * y + 4 * z` a square (OEIS A275409). -/
noncomputable def squareLinearFormRepresentationCount (n : ℕ) : ℕ :=
  let is_sq (k : ℕ) : Prop := k.sqrt * k.sqrt = k
  let M : ℕ := n.sqrt + 1
  let R : Finset ℕ := range M
  let search_space : Finset (ℕ × (ℕ × (ℕ × ℕ))) := R.product (R.product (R.product R))
  search_space.sum fun p : ℕ × (ℕ × (ℕ × ℕ)) =>
    let w := p.fst
    let x := p.snd.fst
    let y := p.snd.snd.fst
    let z := p.snd.snd.snd
    let sum_sq := 2 * w^2 + x^2 + y^2 + z^2
    let lin_comb := w + x + 2 * y + 4 * z
    if sum_sq = n ∧ is_sq lin_comb
    then 1
    else 0

/-- The two source values with no restricted quadratic representation. -/
def A275409_zero_set : Finset ℕ :=
  {3, 10}

/-- The twenty-three singleton-count values for the restricted quadratic representation. -/
def A275409_one_set : Finset ℕ :=
  {0, 2, 7, 8, 9, 12, 14, 15, 22, 23, 24, 25, 36, 39, 44, 45, 60, 87, 98, 106, 110, 111, 183}

/-- Part (i) of Sun's conjecture in OEIS A275409, zero values: for every `n`,
`squareLinearFormRepresentationCount n > 0` if and only if `n ∉ {3, 10}`. -/
def squareLinearFormZeroClassification : Prop :=
  ∀ n : ℕ, squareLinearFormRepresentationCount n > 0 ↔ n ∉ A275409_zero_set

/-- Part (i) of Sun's conjecture in OEIS A275409, zero values: for every `n`,
`squareLinearFormRepresentationCount n > 0` if and only if `n ∉ {3, 10}`.

Moved from `OpenConjectures/NumberTheory/OeisA275409`. -/
public theorem_wanted squareLinearFormZeroClassification_holds : squareLinearFormZeroClassification

/-- Part (i) of Sun's conjecture in OEIS A275409, singletons: for every `n`,
`squareLinearFormRepresentationCount n = 1` if and only if `n ∈ A275409_one_set`. -/
def squareLinearFormSingletonClassification : Prop :=
  ∀ n : ℕ, squareLinearFormRepresentationCount n = 1 ↔ n ∈ A275409_one_set

/-- Part (i) of Sun's conjecture in OEIS A275409, singletons: for every `n`,
`squareLinearFormRepresentationCount n = 1` if and only if `n ∈ A275409_one_set`.

Moved from `OpenConjectures/NumberTheory/OeisA275409`. -/
public theorem_wanted squareLinearFormSingletonClassification_holds : squareLinearFormSingletonClassification

end MathlibExt.NumberTheory.OeisA275409Wanted
