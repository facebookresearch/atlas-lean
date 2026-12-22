/-
Copyright 2025 The Formal Conjectures Authors.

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

/- The Meta notice covers integration changes; the original notice covers upstream code. -/

module

public import Mathlib.NumberTheory.Fermat
public import Batteries.Util.ProofWanted

/-!
# Compositeness of Fermat numbers beyond F₄

The statement asks whether every F_n = 2^(2^n)+1 with n > 4 is composite.
Mathlib proves F_n ≥ 3, so non-primality is equivalent to having a proper divisor
greater than one. F₄ = 65537 is prime, so the strict threshold matters. The retrieved
encyclopedic and sequence references list the universal tail question as open.
The book citation is retained as bibliography; its text was not inspected here.

References and upstream attribution:

* problem_source: Michal Křížek, Florian Luca, and Lawrence Somer, 17 Lectures on Fermat
  Numbers: From Number Theory to Geometry, CMS Books in Mathematics, Springer, 2001, pp.
  158–159.
  https://doi.org/10.1007/978-0-387-21850-2
* problem_source: Wikipedia, List of unsolved problems in mathematics, revision 1366636767,
  Number theory.
  https://en.wikipedia.org/w/index.php?title=List_of_unsolved_problems_in_mathematics&oldid=1366636767#Number_theory
* problem_source: Wikipedia, Fermat number, revision 1371443934 (2026-08-26).
  https://en.wikipedia.org/w/index.php?title=Fermat_number&oldid=1371443934
* https://doi.org/10.1007/s00283-016-9644-3
* https://github.com/google-deepmind/formal-conjectures/blob/b82b08faa9006484021c12005ab41287fb2ffb69/FormalConjectures/Wikipedia/Fermat.lean
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FermatNumbersCompositeBeyondFourWanted

/-- Every Fermat number whose index is strictly greater than four is not prime. -/
def conjecture : Prop :=
  ∀ n : ℕ, 4 < n → ¬ Nat.Prime (Nat.fermatNumber n)

/-- Every Fermat number whose index is strictly greater than four is not prime.

Moved from `OpenConjectures/NumberTheory/FermatNumbersCompositeBeyondFour`. -/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.FermatNumbersCompositeBeyondFourWanted
