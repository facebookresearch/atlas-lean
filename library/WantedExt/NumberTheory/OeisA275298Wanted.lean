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

public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# orderedCubicFourSquarePositivity

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A275298
* https://oeis.org/A275298/b275298.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/a275298_conjecture_i_positivity.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/275298_26a55dda.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/275298_26a55dda.lean
-/

namespace MathlibExt.NumberTheory.OeisA275298Wanted

open Nat Int Finset

/-- The number of `(w, x, y, z)` in ℕ⁴ with `w ^ 3 + x ^ 2 + y ^ 2 + z ^ 2 = n`, `w ≤ x` and `x - w`
a square, `y ≤ z` and `w < z` (OEIS A275298). -/
def orderedCubicFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let bound := n + 1
  (range bound).sum fun w =>
    (range bound).sum fun x =>
      (range bound).sum fun y =>
        (range bound).sum fun z =>
          let sum_eq_n : Prop := w^3 + x^2 + y^2 + z^2 = n
          let x_minus_w_sq : Prop := x ≥ w ∧ (sqrt (x - w))^2 = x - w
          let ordering : Prop := y ≤ z ∧ w < z
          if sum_eq_n ∧ x_minus_w_sq ∧ ordering then
            1
          else
            0

/-- The positivity clause of part (i) of Sun's conjecture in OEIS A275298:
`orderedCubicFourSquareRepresentationCount n > 0` for every `n > 0`. -/
def orderedCubicFourSquarePositivity : Prop :=
  ∀ (n : ℕ), n > 0 → orderedCubicFourSquareRepresentationCount n > 0

/-- The positivity clause of part (i) of Sun's conjecture in OEIS A275298:
`orderedCubicFourSquareRepresentationCount n > 0` for every `n > 0`.

Moved from `OpenConjectures/NumberTheory/OeisA275298`. -/
public theorem_wanted orderedCubicFourSquarePositivity_holds : orderedCubicFourSquarePositivity

end MathlibExt.NumberTheory.OeisA275298Wanted
