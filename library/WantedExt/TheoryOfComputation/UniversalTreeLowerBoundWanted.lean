/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Games.UniversalTree
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log

/-!
# A quasipolynomial lower bound on universal trees

Let `ℓ` and `h` be positive integers. The number of leaves of each `(ℓ, h)`-universal
tree is then at least `C(⌊log₂ ℓ⌋ + h - 1, h - 1)`, where `C(a, b)` is the binomial
coefficient. The source compares this bound with the quasipolynomial universal trees of Jurdziński
and Lazić (its Theorem 2.2), stated on main as
`Cslib.UniversalTreeWanted.quasipolynomial_universal_tree`: the two agree within a small polynomial
factor.

## Main statements

* `Cslib.UniversalTreeWanted.choose_le_size_of_isUniversal`: the lower bound.

## References

* W. Czerwiński, L. Daviaud, N. Fijalkow, M. Jurdziński, R. Lazić and P. Parys, "Universal trees
  grow inside separating automata: quasi-polynomial lower bounds for parity games", *Proceedings of
  the 30th ACM-SIAM SODA*, 2019 (not read; unverified); read as arXiv:1807.10546v2: Sections 2.2
  and 2.3 (PDF pp. 4–5), Theorem 2.2 (PDF p. 5) and Section 2.4, Theorem 2.3 and its proof
  (PDF pp. 5–6).
-/

public section

set_option autoImplicit false

namespace Cslib.UniversalTreeWanted

/-- **Quasipolynomial lower bound on universal trees.** Let `ℓ` and `h` be positive integers.
For each `(ℓ, h)`-universal tree `T`, its number of leaves `T.size` is at least the binomial
coefficient `C(⌊log₂ ℓ⌋ + h - 1, h - 1) = (Nat.log 2 ℓ + h - 1).choose (h - 1)`, where
`Nat.log 2 ℓ = ⌊log₂ ℓ⌋`.

Here `(ℓ, h)`-universal is `IsUniversal ℓ h T`: every tree of height `h`, all of whose leaves lie at
depth `h`, and with exactly `ℓ` leaves embeds into `T`, by an embedding (`Embeds`) that sends
leaves to leaves; nothing is assumed about the height of `T`. The source proves this bound for its
own universality, under which all ordered trees of height `≤ h` with `≤ ℓ` leaves embed, by
embeddings that may send a leaf to an inner node; it does not prove the bound for `IsUniversal`,
which follows from the source's Theorem 2.3 by a padding argument (derived here).

Source: the ATLAS roadmap page *Quasipolynomial lower bound on universal trees*; W. Czerwiński,
L. Daviaud, N. Fijalkow, M. Jurdziński, R. Lazić and P. Parys, "Universal trees grow inside
separating automata: quasi-polynomial lower bounds for parity games", *Proceedings of the 30th
ACM-SIAM SODA*, 2019 (not read; unverified); read as arXiv:1807.10546v2: Section 2.3, the
definition of universal trees (PDF pp. 4–5), and Section 2.4, Theorem 2.3 and its proof
(PDF pp. 5–6). -/
public theorem_wanted choose_le_size_of_isUniversal {ℓ h : ℕ} (hℓ : 0 < ℓ) (hh : 0 < h)
    {T : Tree} (hT : IsUniversal ℓ h T) :
    (Nat.log 2 ℓ + h - 1).choose (h - 1) ≤ T.size

end Cslib.UniversalTreeWanted
