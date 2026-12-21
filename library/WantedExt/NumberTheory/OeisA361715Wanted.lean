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
public import Mathlib.Data.Int.ModEq
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Truncated Apéry supercongruence

OEIS A361715, revision22. The source range excludes k=n.
Canonical multichoose represents the source binomial expression at positive inputs.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A361715
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_361715_conjecture_2.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/361715_aa75c176.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/361715_aa75c176.lean
-/

namespace MathlibExt.NumberTheory.OeisA361715Wanted

/-- Σ_{k=0}^{n−1} C(n,k)²·C(n+k−1,k). -/
def truncatedAperySum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (n.choose k) ^ 2 * n.multichoose k

/-- Conjecture 2 of OEIS A361715: for every prime p ≥ 5 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).
-/
def truncated_apery_prime_power_congruence : Prop :=
  ∀ p r : ℕ, p.Prime → 5 ≤ p → 2 ≤ r →
    Int.ModEq (p ^ (3 * r + 3)) (truncatedAperySum (p ^ r))
      (truncatedAperySum (p ^ (r - 1)))

/-- Conjecture 2 of OEIS A361715: for every prime p ≥ 5 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).

Moved from `OpenConjectures/NumberTheory/OeisA361715`. -/
public theorem_wanted truncated_apery_prime_power_congruence_holds : truncated_apery_prime_power_congruence

end MathlibExt.NumberTheory.OeisA361715Wanted
