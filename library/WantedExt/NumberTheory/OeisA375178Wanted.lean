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
# Odd multichoose-power supercongruence

OEIS A375178, revision22. The selected target is the parameterized odd-power family.
The separate cubic helper a is excluded. Source parameters m are positive.
Source: the indicated archived OEIS entry and its revision, with original notices above.
The target is a closed, unproved supercongruence. It supplies no resolution or proof credit.
Fresh source descriptions, bibliography and credits accompany the module; exact quotes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A375178
* https://arxiv.org/abs/1111.3057
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Isolated/oeis_375178_conjecture_2b.lean
* https://github.com/epoch-research/LeanOpenProblems/blob/782ad77ad7dd1182f7b21c1601f9b50a14344a35/apn/data/oeis/Sources/375178_e6c832a6.lean
* https://github.com/google-deepmind/formal-conjectures/blob/67338a157bbb8d87e9a349d662f82a868bda6327/FormalConjectures/OEIS/Auto/375178_e6c832a6.lean
-/

namespace MathlibExt.NumberTheory.OeisA375178Wanted

/-- Σ_{k=0}^{n−1} C(n+k−1,k)^(2m+1). -/
def oddMultichoosePowerSum (m n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, (n.multichoose k) ^ (2 * m + 1)

/-- OEIS A375178: for every m ≥ 1, r ≥ 2 and prime p ≥ 2m + 5, b_m(pʳ) ≡ b_m(pʳ⁻¹) (mod
p^(3r+2m+1)). -/
def odd_multichoose_power_supercongruence : Prop :=
  ∀ m r p : ℕ, 1 ≤ m → 2 ≤ r → p.Prime → 2 * m + 5 ≤ p →
    Nat.ModEq (p ^ (3 * r + 2 * m + 1)) (oddMultichoosePowerSum m (p ^ r))
      (oddMultichoosePowerSum m (p ^ (r - 1)))

/-- OEIS A375178: for every m ≥ 1, r ≥ 2 and prime p ≥ 2m + 5, b_m(pʳ) ≡ b_m(pʳ⁻¹) (mod
p^(3r+2m+1)).

Moved from `OpenConjectures/NumberTheory/OeisA375178`. -/
public theorem_wanted odd_multichoose_power_supercongruence_holds : odd_multichoose_power_supercongruence

end MathlibExt.NumberTheory.OeisA375178Wanted
