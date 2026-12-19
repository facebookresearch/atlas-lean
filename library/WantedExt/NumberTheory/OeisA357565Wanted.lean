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
# Weighted multichoose supercongruence

OEIS A357565, revision10. Only the selected prime-power assertion is retained;
its other conjectures and unused two-parameter helper are not additional targets.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A357565
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/A357565_conjecture_2.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/357565_28f73f3b.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/357565_28f73f3b.lean
-/

namespace MathlibExt.NumberTheory.OeisA357565Wanted

/-- Σ_{k=0}^{n} (3·C(n+k−1,k)² + 2·C(n+k−1,k)³). -/
def weightedMultichooseSum (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1),
    (3 * (n.multichoose k) ^ 2 + 2 * (n.multichoose k) ^ 3)

/-- Conjecture 2 of OEIS A357565: for every prime p ≥ 3 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).
-/
def weighted_multichoose_prime_power_congruence : Prop :=
  ∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (weightedMultichooseSum (p ^ r))
      (weightedMultichooseSum (p ^ (r - 1)))

/-- Conjecture 2 of OEIS A357565: for every prime p ≥ 3 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).

Moved from `OpenConjectures/NumberTheory/OeisA357565`. -/
public theorem_wanted weighted_multichoose_prime_power_congruence_holds : weighted_multichoose_prime_power_congruence

end MathlibExt.NumberTheory.OeisA357565Wanted
