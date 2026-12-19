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

public import WantedExt.NumberTheory.AperySumsWanted
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Supercongruences for an Apéry linear combination

OEIS A357958, revision14; Peter Bala, October2022.
The separate product sequence u is excluded; its reported failure does not refute this sum.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A357958
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_357958_conjecture_01.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_357958_conjecture_02.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/357958_3a9784af.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/357958_3a9784af.lean
-/

namespace MathlibExt.NumberTheory.OeisA357958Wanted

open MathlibExt.NumberTheory.AperySumsWanted

/-- 5·aperyZetaThree(n) + 14·aperyZetaTwo(n − 1). -/
def aperyLinearCombination (n : ℕ) : ℕ :=
  5 * aperyZetaThree n + 14 * aperyZetaTwo (n - 1)

/-- Conjecture 1 of OEIS A357958: for every prime p ≥ 5, a(p) ≡ a(1) (mod p⁵). -/
def apery_linear_combination_prime_congruence : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    Nat.ModEq (p ^ 5) (aperyLinearCombination p) (aperyLinearCombination 1)

/-- Conjecture 1 of OEIS A357958: for every prime p ≥ 5, a(p) ≡ a(1) (mod p⁵).

Moved from `OpenConjectures/NumberTheory/OeisA357958`. -/
public theorem_wanted apery_linear_combination_prime_congruence_holds : apery_linear_combination_prime_congruence

/-- Conjecture 2 of OEIS A357958: for every prime p ≥ 3 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).
-/
def apery_linear_combination_prime_power_congruence : Prop :=
  ∀ p r : ℕ, p.Prime → 3 ≤ p → 2 ≤ r →
    Nat.ModEq (p ^ (3 * r + 3)) (aperyLinearCombination (p ^ r))
      (aperyLinearCombination (p ^ (r - 1)))

/-- Conjecture 2 of OEIS A357958: for every prime p ≥ 3 and r ≥ 2, a(pʳ) ≡ a(pʳ⁻¹) (mod p^(3r+3)).

Moved from `OpenConjectures/NumberTheory/OeisA357958`. -/
public theorem_wanted apery_linear_combination_prime_power_congruence_holds : apery_linear_combination_prime_power_congruence

end MathlibExt.NumberTheory.OeisA357958Wanted
