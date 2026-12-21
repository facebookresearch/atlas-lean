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

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Catalan numbers and two squares

The Catalan indices are positive and nondecreasing, exactly as specified by the source sequence
definition. The square indices are nonnegative and nondecreasing. The counter implementation is
unnecessary for this equivalent source-existence formulation.

Closed propositions below denote unproved source targets. No proof or answer is supplied.
Current status is qualified by the archived source; source allocation is not release approval.

## Mathematical sources
* http://maths.nju.edu.cn/~zwsun/179b.pdf
* https://arxiv.org/abs/1701.05868
* https://doi.org/10.1016/j.jnt.2016.11.008
* https://oeis.org/A303543
* https://oeis.org/A303543/b303543.txt

## Immutable code sources
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_A303543_conjecture_1.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/303543_fd265658.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/303543_fd265658.lean
-/

namespace MathlibExt.NumberTheory.OeisA303543Wanted

/-- Every integer above one is a sum of two squares and two positive-index Catalan numbers. -/
def catalanTwoSquareUniversality : Prop :=
  ∀ n : ℕ, 1 < n → ∃ a b k m : ℕ,
    a ≤ b ∧ 0 < k ∧ k ≤ m ∧ n = a ^ 2 + b ^ 2 + catalan k + catalan m

/-- Every integer above one is a sum of two squares and two positive-index Catalan numbers.

Moved from `OpenConjectures/NumberTheory/OeisA303543`. -/
public theorem_wanted catalanTwoSquareUniversality_holds : catalanTwoSquareUniversality

end MathlibExt.NumberTheory.OeisA303543Wanted
