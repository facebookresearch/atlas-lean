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
# Ordered dyadic four-square representations

Only source part (ii) is selected. Its order restriction is x ≤ z, whereas the source sequence
counter uses x ≤ y; those two statements are kept distinct. No count helper for the other
restriction is imported into this target.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* https://arxiv.org/abs/1604.06723
* https://oeis.org/A275678
* https://oeis.org/A275678/b275678.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A275678_conjecture_ii.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/275678_0442846c.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/275678_0442846c.lean
-/

namespace MathlibExt.NumberTheory.OeisA275678Wanted

/-- Every positive integer is `4 ^ k * (1 + 4 * x ^ 2 + y ^ 2) + z ^ 2` for some natural numbers
`k`, `x`, `y`, `z` with `x ≤ z`. -/
def orderedDyadicFourSquareUniversality : Prop :=
  ∀ n : ℕ, 0 < n → ∃ k x y z : ℕ,
    n = 4 ^ k * (1 + 4 * x ^ 2 + y ^ 2) + z ^ 2 ∧ x ≤ z

/-- Every positive integer is `4 ^ k * (1 + 4 * x ^ 2 + y ^ 2) + z ^ 2` for some natural numbers
`k`, `x`, `y`, `z` with `x ≤ z`.

Moved from `OpenConjectures/NumberTheory/OeisA275678`. -/
public theorem_wanted orderedDyadicFourSquareUniversality_holds : orderedDyadicFourSquareUniversality

end MathlibExt.NumberTheory.OeisA275678Wanted
