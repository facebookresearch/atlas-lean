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

public import Mathlib.Data.Nat.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Universal mixed cubic and quartic forms

The source gives eight independent universal forms. Each has its own closed proposition, and every
variable is a nonnegative integer. The combined source record is accounted for by all eight
components, without assuming any component.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://oeis.org/A262824
* https://oeis.org/A262824/b262824.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_262824_conjecture_i_and_ii.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/262824_6792e71c.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/262824_6792e71c.lean
-/

namespace MathlibExt.NumberTheory.OeisA262824Wanted

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3` for some natural numbers `w`,
`x`, `y`, `z`. -/
def squareCubicCubicTripleUniversality : Prop :=
  ∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3` for some natural numbers `w`,
`x`, `y`, `z`.

Moved from `OpenConjectures/NumberTheory/OeisA262824`. -/
public theorem_wanted squareCubicCubicTripleUniversality_holds : squareCubicCubicTripleUniversality

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3` for some natural numbers `w`,
`x`, `y`, `z`. -/
def squareTwoCubicsFourfoldCubicUniversality : Prop :=
  ∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3` for some natural numbers `w`,
`x`, `y`, `z`.

Moved from `OpenConjectures/NumberTheory/OeisA262824`. -/
public theorem_wanted squareTwoCubicsFourfoldCubicUniversality_holds : squareTwoCubicsFourfoldCubicUniversality

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 5 * z ^ 3` for some natural numbers `w`,
`x`, `y`, `z`. -/
def squareTwoCubicsFivefoldCubicUniversality : Prop :=
  ∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 5 * z ^ 3

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 5 * z ^ 3` for some natural numbers `w`,
`x`, `y`, `z`.

Moved from `OpenConjectures/NumberTheory/OeisA262824`. -/
public theorem_wanted squareTwoCubicsFivefoldCubicUniversality_holds : squareTwoCubicsFivefoldCubicUniversality

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 3` for some natural numbers `w`,
`x`, `y`, `z`. -/
def squareTwoCubicsSixfoldCubicUniversality : Prop :=
  ∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 3

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 3` for some natural numbers `w`,
`x`, `y`, `z`.

Moved from `OpenConjectures/NumberTheory/OeisA262824`. -/
public theorem_wanted squareTwoCubicsSixfoldCubicUniversality_holds : squareTwoCubicsSixfoldCubicUniversality

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4` for some natural numbers `w`, `x`,
`y`, `z`. -/
def squareTwoCubicsQuarticUniversality : Prop :=
  ∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4` for some natural numbers `w`, `x`,
`y`, `z`.

Moved from `OpenConjectures/NumberTheory/OeisA262824`. -/
public theorem_wanted squareTwoCubicsQuarticUniversality_holds : squareTwoCubicsQuarticUniversality

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4` for some natural numbers `w`,
`x`, `y`, `z`. -/
def squareTwoCubicsTripleQuarticUniversality : Prop :=
  ∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4` for some natural numbers `w`,
`x`, `y`, `z`.

Moved from `OpenConjectures/NumberTheory/OeisA262824`. -/
public theorem_wanted squareTwoCubicsTripleQuarticUniversality_holds : squareTwoCubicsTripleQuarticUniversality

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4` for some natural numbers `w`,
`x`, `y`, `z`. -/
def squareTwoCubicsSixfoldQuarticUniversality : Prop :=
  ∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4

/-- Every natural number is `w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4` for some natural numbers `w`,
`x`, `y`, `z`.

Moved from `OpenConjectures/NumberTheory/OeisA262824`. -/
public theorem_wanted squareTwoCubicsSixfoldQuarticUniversality_holds : squareTwoCubicsSixfoldQuarticUniversality

/-- Every natural number is `2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4` for some natural numbers `w`,
`x`, `y`, `z`. -/
def doubleSquareTwoCubicsQuarticUniversality : Prop :=
  ∀ n : ℕ, ∃ w x y z : ℕ, n = 2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4

/-- Every natural number is `2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4` for some natural numbers `w`,
`x`, `y`, `z`.

Moved from `OpenConjectures/NumberTheory/OeisA262824`. -/
public theorem_wanted doubleSquareTwoCubicsQuarticUniversality_holds : doubleSquareTwoCubicsQuarticUniversality

end MathlibExt.NumberTheory.OeisA262824Wanted
