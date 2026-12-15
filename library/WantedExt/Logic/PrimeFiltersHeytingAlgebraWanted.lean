/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.PrimeIdeal

/-!
# Prime filters of a Heyting algebra

Mathlib's `Order.PFilter H` is a nonempty, infimum-closed, upward-closed subset of a
Heyting algebra `H`. Its predicate `Order.PFilter.IsPrime` says that the complement is an order
ideal. This module states the source's characterizations of properness and primality in terms of
the bottom element and binary suprema.

## Main statement

* `Order.PFilter.proper_and_prime_characterizations`: a filter is proper exactly when it omits
  bottom, and Mathlib's prime-filter predicate is equivalent to properness together with the
  binary-supremum membership condition.

## References

* [M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*
  (1998 lecture notes, Definition 2.5.3, p. 35)][sorensen1998curryhoward].
* [M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*
  (published edition, Definition 2.5.5, p. 45)][sorensen2006curryhoward].
-/

@[expose] public section

namespace Order.PFilter

/-- **Proper and prime filters of a Heyting algebra.** Let `F` be an order filter of a Heyting
algebra `H`. Then:

* `F` is proper, meaning `F ≠ ⊤`, if and only if it does not contain `⊥`;
* Mathlib's predicate `Order.PFilter.IsPrime F`, which says that the complement of `F` is an order
  ideal, holds if and only if `F` is proper and membership of `a ⊔ b` implies membership of `a` or
  membership of `b`.

Source's versions: both the 1998 lecture notes and the published 2006 edition define a proper
filter by `F ≠ H`, and define a prime proper filter by the binary-supremum membership condition.
The source does not prove either equivalence stated here: it neither identifies properness with
omitting `⊥` nor proves equivalence between its supremum condition and Mathlib's complement-ideal
predicate.

Source: [M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*
(1998 lecture notes, Definition 2.5.3, p. 35)][sorensen1998curryhoward] and
[M. H. B. Sørensen and P. Urzyczyn, *Lectures on the Curry–Howard Isomorphism*
(published edition, Definition 2.5.5, p. 45)][sorensen2006curryhoward]. -/
public theorem_wanted proper_and_prime_characterizations {H : Type*} [HeytingAlgebra H]
    (F : Order.PFilter H) :
    (F ≠ ⊤ ↔ (⊥ : H) ∉ F) ∧
      (Order.PFilter.IsPrime F ↔
        F ≠ ⊤ ∧ ∀ {a b : H}, a ⊔ b ∈ F → a ∈ F ∨ b ∈ F)

end Order.PFilter
