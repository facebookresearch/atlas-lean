/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.IntegerPresentation

/-!
# Hilbert's tenth problem over the integers is undecidable: wanted statement

No multi-stack Turing machine decides, from the code of a polynomial equation with integer
coefficients in any positive number of unknowns, whether the equation has a solution in integers.
This file states that result as a wanted statement, for the inputs, instances and yes-instances of
`Cslib.Decidability.HilbertTenth` with the integers coded by `intPresentation`.

## Main statements

* `not_tm2Decidable_hilbertTenth_int`: the wanted statement.

## References

* [Z.-W. Sun, *Further Results on Hilbert's Tenth Problem*][sun2021furtherArxiv]
* [B. Poonen, *Undecidable problems: a sampler*][poonen2014undecidable] (not read; unverified),
  read as arXiv:1204.0299v2
-/

public section

namespace WantedExt.NumberTheory.HilbertTenthOverIntegersWanted

open Cslib.Decidability Cslib.Decidability.HilbertTenth

/-- **Hilbert's tenth problem over the integers is undecidable (wanted).** No multi-stack Turing
machine decides the predicate on natural numbers that holds at `c` exactly when `c` is the code of
an input `(n, L)` of Hilbert's tenth problem with integer coefficients, with `n ≥ 1` unknowns and
every term of `L` carrying exactly `n` exponents, whose polynomial has a zero in `ℤ^n`. Inputs are
coded with Mathlib's codes of pairs and lists (`Nat.pair`; `0` for the empty list and
`1 + Nat.pair a b` for a head of code `a` and a tail of code `b`), natural numbers code themselves,
and a coefficient code `2a` or `2a + 1` stands for `a` or `-a - 1` (`intPresentation`); the
machine reads the code in binary, least significant bit first. There is no bound on `n` or on the
degree; the term list may be empty, and may repeat monomials or contain constant terms.

Source: the ATLAS roadmap page *Hilbert's tenth problem over the integers is undecidable*;
[Z.-W. Sun, *Further Results on Hilbert's Tenth Problem* (§1, pp. 1–2)][sun2021furtherArxiv];
[B. Poonen, *Undecidable problems: a sampler* (§3.2, Theorem 3.2, and §8.1)][poonen2014undecidable]
(not read; unverified), read as arXiv:1204.0299v2 (§3.2, Theorem 3.2, p. 4, and §8.1,
pp. 12–13). -/
theorem_wanted not_tm2Decidable_hilbertTenth_int :
    ¬ TM2Decidable fun c : ℕ => ∃ I : H10Input, Encodable.decode c = some I ∧
      H10Input.IsInstance (⊤ : Subring ℤ) (intPresentation.toCoding.restrict ⊤) I ∧
        H10Input.IsYes (⊤ : Subring ℤ) (intPresentation.toCoding.restrict ⊤) I

end WantedExt.NumberTheory.HilbertTenthOverIntegersWanted
