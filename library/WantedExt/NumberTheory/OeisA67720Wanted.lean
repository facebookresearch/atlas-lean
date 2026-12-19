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
The Meta notice covers integration/adaptation changes and freshly written documentation.
Original software notices retain their own scope; no software license is assigned to
website or paper prose. Exact source excerpts are kept in private review evidence.
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.Prime.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# A totient identity and prime successors

OEIS A067720 asks whether the known exceptionk=8 is the only nonprime successor.
The proposition denotes that affirmative case and supplies no answer.
The zero input does not satisfy the identity.
The source is the archived OEIS entry at its pinned revision. The proposition is
unproved and supplies no proof credit. Source descriptions and citations are newly
written; complete quotation evidence, status qualifications and source hashes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15687):

* https://oeis.org/A067720
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Isolated/OeisA67720.prime_add_one_of_a.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/fc100open/Sources/OEIS/67720.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/67720.lean
* https://oeis.org/A070689
* http://oeis.org/LICENSE
-/

namespace MathlibExt.NumberTheory.OeisA67720Wanted

/-- Every natural k ≠ 8 with φ(k² + 1) = k·φ(k + 1) has k + 1 prime: the affirmative answer to
Stephan's question in OEIS A067720 (2004) whether 8 is the only such k outside A070689. -/
def prime_successor_of_totient_square_identity : Prop :=
  ∀ k : ℕ, Nat.totient (k ^ 2 + 1) = k * Nat.totient (k + 1) →
    k ≠ 8 → (k + 1).Prime

/-- Every natural k ≠ 8 with φ(k² + 1) = k·φ(k + 1) has k + 1 prime: the affirmative answer to
Stephan's question in OEIS A067720 (2004) whether 8 is the only such k outside A070689.

Moved from `OpenConjectures/NumberTheory/OeisA67720`. -/
public theorem_wanted prime_successor_of_totient_square_identity_holds : prime_successor_of_totient_square_identity

end MathlibExt.NumberTheory.OeisA67720Wanted
