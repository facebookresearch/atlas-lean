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
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# dyadicHyperbolaSquareUniversality

This adapts the selected source statement and its necessary definition closure. Representation
counts retain ordering, sign restrictions, exact coefficients and endpoints. Statements with
finite verification bounds are not promoted as open targets.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1701.05868
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A301376
* https://oeis.org/A301376/b301376.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A301376_conjecture.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/301376_ab6f2c46.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/301376_ab6f2c46.lean
-/

namespace MathlibExt.NumberTheory.OeisA301376Wanted

open Nat Int Finset

/-- The source square-sum, ordered residual pair, and bounded dyadic hyperbola condition. -/
def dyadicHyperbolaRepresentation (n x y z w : ℕ) : Prop :=
  x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧ z ≤ w ∧
    ∃ k ∈ Finset.range (n + 1), (x ^ 2 : ℤ) - (3 * y : ℤ) ^ 2 = (4 ^ k : ℤ)

noncomputable instance (n x y z w : ℕ) :
    Decidable (dyadicHyperbolaRepresentation n x y z w) := Classical.dec _

/-- The number of `(x, y, z, w)` in ℕ⁴ with `x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2`, `z ≤ w` and
`x ^ 2 - (3 * y) ^ 2 = 4 ^ k` in ℤ for some `k ≤ n` (OEIS A301376). -/
noncomputable def dyadicHyperbolaFourSquareRepresentationCount (n : ℕ) : ℕ :=
  let R := Finset.range (n + 1)
  let domain : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (R.product R).product (R.product R)
  Finset.card <| domain.filter (fun p : (ℕ × ℕ) × (ℕ × ℕ) =>
    let x := p.fst.fst; let y := p.fst.snd;
    let z := p.snd.fst; let w := p.snd.snd;
    dyadicHyperbolaRepresentation n x y z w
  )

/-- The first clause of Sun's conjecture in OEIS A301376:
`dyadicHyperbolaFourSquareRepresentationCount n > 0` for every `n > 0`. -/
def dyadicHyperbolaSquareUniversality : Prop :=
  ∀ (n : ℕ), n > 0 → dyadicHyperbolaFourSquareRepresentationCount n > 0

/-- The first clause of Sun's conjecture in OEIS A301376:
`dyadicHyperbolaFourSquareRepresentationCount n > 0` for every `n > 0`.

Moved from `OpenConjectures/NumberTheory/OeisA301376`. -/
public theorem_wanted dyadicHyperbolaSquareUniversality_holds : dyadicHyperbolaSquareUniversality

end MathlibExt.NumberTheory.OeisA301376Wanted
