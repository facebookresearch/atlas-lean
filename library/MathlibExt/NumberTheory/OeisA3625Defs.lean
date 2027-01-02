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

public import Mathlib.Data.Nat.Prime.Defs

/-!
# Prime residue classes modulo seven: definitions

The definition used by the statements of `WantedExt.NumberTheory.OeisA79727Wanted`, moved here
unchanged from the former `WantedExt.NumberTheory.OeisA3625Wanted` so that their proofs can import
it.

Kept word for word from the former `WantedExt.NumberTheory.OeisA3625Wanted`: the comments before
`module` and the module documentation below. They describe that module; any statement they record
as deferred there is not proved here.
-/

@[expose] public section

/-!
# Prime residue classes modulo seven

OEIS A003625 records primes in three residue classes. This source-level provider
is shared with the central-binomial supercongruences. The established polynomial
classification is a supporting relationship, not an additional open target.
Source bibliography and original code references accompany the module.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15683):

* https://oeis.org/A003625
* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/3625.lean
* https://oeis.org/index/Pri#primes_decomp_of
-/

namespace MathlibExt.NumberTheory.OeisA3625Wanted

/-- The primes in the source residue classes3,5,6 modulo7. -/
def IsPrimeThreeFiveSixModSeven (p : ℕ) : Prop :=
  p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)

end MathlibExt.NumberTheory.OeisA3625Wanted
