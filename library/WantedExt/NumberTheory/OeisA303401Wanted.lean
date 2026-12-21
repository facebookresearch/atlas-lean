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
# Pentagonal numbers and powers of three

The target is the source equivalent representation statement. Ordering the two pentagonal indices
or the two power indices is unnecessary for existence, by swapping each pair. Natural subtraction
in the pentagonal formula is safe at zero because its product is zero.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* http://math.scichina.com:8081/sciAe/EN/abstract/abstract517007.shtml
* http://maths.nju.edu.cn/~zwsun/179b.pdf
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A303401
* https://oeis.org/A303401/b303401.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_303401_conjecture_1.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/303401_9c631cd4.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/303401_9c631cd4.lean
-/

namespace MathlibExt.NumberTheory.OeisA303401Wanted

/-- Every integer above one is a sum of two pentagonal numbers and two nonnegative powers of
three. -/
def pentagonalPowersOfThreeUniversality : Prop :=
  ∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
    n = a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d

/-- Every integer above one is a sum of two pentagonal numbers and two nonnegative powers of
three.

Moved from `OpenConjectures/NumberTheory/OeisA303401`. -/
public theorem_wanted pentagonalPowersOfThreeUniversality_holds : pentagonalPowersOfThreeUniversality

end MathlibExt.NumberTheory.OeisA303401Wanted
