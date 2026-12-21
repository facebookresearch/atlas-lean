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

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Omissions from ternary power forms

All coefficients are positive, all exponents exceed one, and the omitted integers are positive.
The source exponents are integers greater than one; using naturals gives the same domain after the
explicit lower bounds. The unrelated sequence positivity question is unselected.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* http://math.colgate.edu/~integers/r41/r41.Abstract.html
* http://maths.nju.edu.cn/~zwsun/179b.pdf
* https://oeis.org/A275150
* https://oeis.org/A275150/b275150.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_a275150_conjecture_2_sun.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/275150_545c62d7.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/275150_545c62d7.lean
-/

namespace MathlibExt.NumberTheory.OeisA275150Wanted

/-- Every positive ternary power form of degree at least two in each variable omits infinitely
many positive integers. -/
def ternaryPowerFormInfinitelyManyOmissions : Prop :=
  ∀ a b c i j k : ℕ, 0 < a → 0 < b → 0 < c → 1 < i → 1 < j → 1 < k →
    Set.Infinite {n : ℕ+ | ¬ ∃ x y z : ℕ, (n : ℕ) = a * x ^ i + b * y ^ j + c * z ^ k}

/-- Every positive ternary power form of degree at least two in each variable omits infinitely
many positive integers.

Moved from `OpenConjectures/NumberTheory/OeisA275150`. -/
public theorem_wanted ternaryPowerFormInfinitelyManyOmissions_holds : ternaryPowerFormInfinitelyManyOmissions

end MathlibExt.NumberTheory.OeisA275150Wanted
