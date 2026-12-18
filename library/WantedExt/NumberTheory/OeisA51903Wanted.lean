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

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.Ring.Parity
public import Batteries.Util.ProofWanted

@[expose] public section

/-!
# Congruence questions for maximal prime multiplicity

OEIS A051903 poses three historical existence questions. Only the separately
unanswered composite totient question is retained here as an affirmative-answer
proposition, with no answer asserted. Archived revision 152, comment 12, reports
answers to the odd all-base and power-of-two questions; those claims are held
without independently verified resolution credit. The exponent function is
total at zero; source inputs are positive.
The source is the archived OEIS entry at its pinned revision. The proposition is
unproved and supplies no proof credit. Source descriptions and citations are newly
written; complete quotation evidence, status qualifications and source hashes are private.

Source credits, bibliography and immutable code URLs: `SOURCE-CONTEXT.md`.

Statement sources, from the module's former `SOURCE-CONTEXT.md` (kept in pull request #15687):

* https://oeis.org/A051903
* http://www.math.bas.bg/infres/MathBalk/MB-05/MB-05-105-108.pdf
* https://arxiv.org/abs/2104.01841
* https://doi.org/10.1090/S0002-9939-1969-0241373-5
* https://github.com/google-deepmind/formal-conjectures/blob/62f56e8e4dab933a720f649721875c478b0ecf1c/FormalConjectures/OEIS/51903.lean
* https://mathworld.wolfram.com/NivensConstant.html
* https://zenodo.org/records/23064142
-/

namespace MathlibExt.NumberTheory.OeisA51903Wanted

/-- Largest prime multiplicity in the natural factorization; zero for an empty support. -/
def maxPrimeExponent (n : ℕ) : ℕ := n.factorization.support.sup n.factorization

/-- Some composite n > 4 satisfies n ≡ a(n) (mod φ(n)), where a(n) is the largest exponent in the
prime factorization of n: the affirmative answer to Ordowski's question (*) in OEIS A051903
(2019). -/
def composite_totient_max_exponent_congruence_exists : Prop :=
  ∃ n : ℕ, 4 < n ∧ ¬ n.Prime ∧ Nat.ModEq n.totient n (maxPrimeExponent n)

/-- Some composite n > 4 satisfies n ≡ a(n) (mod φ(n)), where a(n) is the largest exponent in the
prime factorization of n: the affirmative answer to Ordowski's question (*) in OEIS A051903
(2019).

Moved from `OpenConjectures/NumberTheory/OeisA51903`. -/
public theorem_wanted composite_totient_max_exponent_congruence_exists_holds : composite_totient_max_exponent_congruence_exists


end MathlibExt.NumberTheory.OeisA51903Wanted
