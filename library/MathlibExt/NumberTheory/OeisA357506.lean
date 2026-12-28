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

public import MathlibExt.NumberTheory.AperySumsDefs
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Batteries.Util.ProofWanted
import MathlibExt.NumberTheory.OeisA357506.BinomialSums
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/-!
# Supercongruence for an Apéry cube product

OEIS A357506, revision12; Peter Bala, October2022.
The source sequence has offset1. The totalized value at0 is not a source claim.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A357506
* https://arxiv.org/abs/1401.0854
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_a357506_conjecture_0.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/357506_22f0285b.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/357506_22f0285b.lean
-/

namespace MathlibExt.NumberTheory.OeisA357506Wanted

open MathlibExt.NumberTheory.AperySumsWanted

/-- aperyZetaTwo(n)³·aperyZetaTwo(n − 1). -/
def aperyCubeProduct (n : ℕ) : ℕ := aperyZetaTwo n ^ 3 * aperyZetaTwo (n - 1)

/-- OEIS A357506: for every prime p ≥ 3, a(p) ≡ 27 (mod p⁵). -/
@[nolint defsWithUnderscore]
def apery_cube_product_prime_congruence : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → Nat.ModEq (p ^ 5) (aperyCubeProduct p) 27

/-- OEIS A357506: for every prime p ≥ 3, a(p) ≡ 27 (mod p⁵).

Moved from `OpenConjectures/NumberTheory/OeisA357506`. -/
public theorem apery_cube_product_prime_congruence_holds :
    apery_cube_product_prime_congruence := by
  intro p hp h₃
  by_cases h : 7 ≤ p
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    delta aperyCubeProduct aperyZetaTwo
    push_cast
    exact MathlibExt.NumberTheory.OeisA357506.cubeProduct_eq hp h
  · have h' : p = 3 ∨ p = 5 := by interval_cases p <;> norm_num at *
    rcases h' with rfl | rfl <;> decide

end MathlibExt.NumberTheory.OeisA357506Wanted
