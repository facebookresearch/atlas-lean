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

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Divisor-sum remainder five

OEIS A076495 records the least positive witness of each remainder, using zero
when no witness exists. The source marks the zero entry for remainderfive as
conjectural. The target directly states the equivalent nonexistence claim.
The source is the archived OEIS entry at its pinned revision. The proposition is
unproved and supplies no proof credit. Source descriptions and citations are newly
written; complete quotation evidence, status qualifications and source hashes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15687):

* https://oeis.org/A076495
* http://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2637.pdf
* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/76495.lean
-/

namespace MathlibExt.NumberTheory.OeisA76495Wanted

/-- The conjecture of OEIS A076495 that no positive integer n has σ(n) mod n = 5, σ the sum of
divisors. -/
def divisor_sum_remainder_five_impossible : Prop :=
  ∀ n : ℕ, 0 < n → ArithmeticFunction.sigma 1 n % n ≠ 5

/-- The conjecture of OEIS A076495 that no positive integer n has σ(n) mod n = 5, σ the sum of
divisors.

Moved from `OpenConjectures/NumberTheory/OeisA76495`. -/
public theorem_wanted divisor_sum_remainder_five_impossible_holds : divisor_sum_remainder_five_impossible

end MathlibExt.NumberTheory.OeisA76495Wanted
