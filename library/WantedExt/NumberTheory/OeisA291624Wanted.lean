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
# primeTripleFourSquareUniversality

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1701.05868
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A291624
* https://oeis.org/A291624/b291624.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_291624_conjecture_1.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/291624_8d619ef1.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/291624_8d619ef1.lean
-/

namespace MathlibExt.NumberTheory.OeisA291624Wanted

open Nat Int Finset

/-- The number of `(x, y, z, w)` in ℕ⁴ with `x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n` such that
`p = x + 2 * y + 5 * z`, `p - 2` and `p + 4` are all prime (OEIS A291624). -/
def primeTripleFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let B : ℕ := sqrt n
  Finset.sum (Finset.range (B + 1)) fun x =>
  Finset.sum (Finset.range (B + 1)) fun y =>
  Finset.sum (Finset.range (B + 1)) fun z =>
    let sq_sum_xyz := x^2 + y^2 + z^2
    if sq_sum_xyz ≤ n then
      let r := n - sq_sum_xyz
      let w := sqrt r
      if w^2 = r then
        let p := x + 2 * y + 5 * z
        if Nat.Prime p ∧ Nat.Prime (p - 2) ∧ Nat.Prime (p + 4)
        then 1
        else 0
      else 0
    else 0

/-- Sun's conjecture in OEIS A291624: `primeTripleFourSquareRepresentationCount n > 0` for every
`n > 1` not divisible by `4`. -/
def primeTripleFourSquareUniversality : Prop :=
  ∀ (n : ℕ), n > 1 ∧ ¬ (4 ∣ n) → primeTripleFourSquareRepresentationCount n > 0

/-- Sun's conjecture in OEIS A291624: `primeTripleFourSquareRepresentationCount n > 0` for every
`n > 1` not divisible by `4`.

Moved from `OpenConjectures/NumberTheory/OeisA291624`. -/
public theorem_wanted primeTripleFourSquareUniversality_holds : primeTripleFourSquareUniversality

end MathlibExt.NumberTheory.OeisA291624Wanted
