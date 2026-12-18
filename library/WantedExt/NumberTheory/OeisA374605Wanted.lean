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

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Interval divisibility for a weighted Apéry sum

OEIS A374605, revision19. The inclusive integer interval starts at the ceiling
of (2p+1)/3. The integer expression (2p+3)/3 gives exactly that ceiling.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A374605
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_374605_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/374605_232ef4ac.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/374605_232ef4ac.lean
-/

namespace MathlibExt.NumberTheory.OeisA374605Wanted

/-- Σ_{k=0}^{n} C(n,k)²·C(n+k,k)·C(3n+2k,n). -/
def weightedAperyBinomialSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k) ^ 2 * (n + k).choose k *
    (3 * n + 2 * k).choose n

/-- OEIS A374605: for every prime p ≥ 5, p³ divides a(n) for every n with ⌈(2p + 1)/3⌉ ≤ n ≤ p − 1.
-/
def apery_weighted_interval_prime_cube_divisibility : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n : ℕ,
    (2 * p + 3) / 3 ≤ n → n ≤ p - 1 → p ^ 3 ∣ weightedAperyBinomialSum n

/-- OEIS A374605: for every prime p ≥ 5, p³ divides a(n) for every n with ⌈(2p + 1)/3⌉ ≤ n ≤ p − 1.

Moved from `OpenConjectures/NumberTheory/OeisA374605`. -/
public theorem_wanted apery_weighted_interval_prime_cube_divisibility_holds : apery_weighted_interval_prime_cube_divisibility

end MathlibExt.NumberTheory.OeisA374605Wanted
