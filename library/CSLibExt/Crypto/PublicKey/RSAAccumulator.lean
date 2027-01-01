/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Accumulators in a group of unknown order

Fix a group $G$ of unknown order with an element $g$, and a hash $H$ from elements to primes. The
accumulator of a finite set $S$ is $g^{\prod_{x \in S} H(x)}$; a membership proof for an element
of $S$ and a non-membership proof, built from Bézout coefficients, for an element outside $S$ are
checked by one equation each.

A group of unknown order is here a finite group, as in the Strong RSA assumption
`Cslib.Crypto.PublicKey.Assumptions.strongRSA`, whose groups are finite; that its order is unknown
is a computational assumption with no counterpart in these definitions, which are algebraic and do
not use the Strong RSA assumption.

## Main definitions

* `Cslib.Crypto.PublicKey.Accumulator.accumulate`: the accumulator of a finite set.
* `Cslib.Crypto.PublicKey.Accumulator.add`: adding an element to the accumulator.
* `Cslib.Crypto.PublicKey.Accumulator.membershipProof` and
  `Cslib.Crypto.PublicKey.Accumulator.VerifiesMembership`: membership proofs and their check.
* `Cslib.Crypto.PublicKey.Accumulator.nonMembershipProof` and
  `Cslib.Crypto.PublicKey.Accumulator.VerifiesNonMembership`: non-membership proofs and their
  check.

## References

* J. Benaloh and M. de Mare, *One-Way Accumulators: A Decentralized Alternative to Digital
  Signatures*, EUROCRYPT 1993, LNCS 765 (1994) (not read; unverified)

* J. Li, N. Li and R. Xue, *Universal Accumulators with Efficient Nonmembership Proofs*, ACNS
  2007, LNCS 4521 (2007) (not read; unverified)

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*
  (not read; unverified)][boneh2023graduate]
-/

public section

namespace Cslib.Crypto.PublicKey.Accumulator

variable {G X : Type*} [Group G]

/-- **Accumulator of a finite set.** Let $(G, g)$ be a group of unknown order and $H$ a hash
from elements to primes. The accumulator of a finite set $S$ is $c = g^{\prod_{x \in S} H(x)}$.
The formula uses neither that $G$ is finite nor that the values of $H$ are prime.

Source: J. Benaloh and M. de Mare, *One-Way Accumulators: A Decentralized Alternative to Digital
Signatures*, EUROCRYPT 1993, LNCS 765 (1994); J. Li, N. Li and R. Xue, *Universal Accumulators
with Efficient Nonmembership Proofs*, ACNS 2007, LNCS 4521 (2007); and [D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography*][boneh2023graduate] (not read; unverified). -/
def accumulate [_hG : Finite G] (g : G) (H : X → ℕ) (_hH : ∀ x, (H x).Prime) (S : Finset X) :
    G :=
  g ^ ∏ x ∈ S, H x

/-- **Adding an element to the accumulator.** Let $(G, g)$ be a group of unknown order and $H$ a
hash from elements to primes. Adding an element $x \notin S$ to the accumulator $c$ of a finite
set $S$ raises $c$ to $H(x)$. The formula uses neither that $G$ is finite, nor that the values of
$H$ are prime, nor that $c$ is the accumulator of $S$, nor that $x \notin S$.

Source: J. Benaloh and M. de Mare, *One-Way Accumulators: A Decentralized Alternative to Digital
Signatures*, EUROCRYPT 1993, LNCS 765 (1994); J. Li, N. Li and R. Xue, *Universal Accumulators
with Efficient Nonmembership Proofs*, ACNS 2007, LNCS 4521 (2007); and [D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography*][boneh2023graduate] (not read; unverified). -/
def add [_hG : Finite G] (g : G) (H : X → ℕ) (_hH : ∀ x, (H x).Prime) (S : Finset X) (c : G)
    (_hc : c = accumulate g H _hH S) (x : X) (_hx : x ∉ S) : G :=
  c ^ H x

/-- **Membership proof.** Let $(G, g)$ be a group of unknown order and $H$ a hash from elements
to primes. A membership proof for an element $x$ of a finite set $S$ is
$a = g^{\prod_{y \in S \setminus \{x\}} H(y)}$. The formula uses neither that $G$ is finite, nor
that the values of $H$ are prime, nor that $x \in S$.

Source: J. Benaloh and M. de Mare, *One-Way Accumulators: A Decentralized Alternative to Digital
Signatures*, EUROCRYPT 1993, LNCS 765 (1994); J. Li, N. Li and R. Xue, *Universal Accumulators
with Efficient Nonmembership Proofs*, ACNS 2007, LNCS 4521 (2007); and [D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography*][boneh2023graduate] (not read; unverified). -/
def membershipProof [_hG : Finite G] [DecidableEq X] (g : G) (H : X → ℕ)
    (_hH : ∀ x, (H x).Prime) (S : Finset X) (x : X) (_hx : x ∈ S) : G :=
  g ^ ∏ y ∈ S.erase x, H y

/-- **Checking a membership proof.** Let $G$ be a group of unknown order and $H$ a hash from
elements to primes. A membership proof $a$ for an element $x$ is checked against an accumulator
$c$ by $a^{H(x)} = c$. The check uses neither that $G$ is finite nor that the values of $H$ are
prime.

Source: J. Benaloh and M. de Mare, *One-Way Accumulators: A Decentralized Alternative to Digital
Signatures*, EUROCRYPT 1993, LNCS 765 (1994); J. Li, N. Li and R. Xue, *Universal Accumulators
with Efficient Nonmembership Proofs*, ACNS 2007, LNCS 4521 (2007); and [D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography*][boneh2023graduate] (not read; unverified). -/
def VerifiesMembership [_hG : Finite G] (H : X → ℕ) (_hH : ∀ x, (H x).Prime) (c a : G) (x : X) :
    Prop :=
  a ^ H x = c

/-- **Non-membership proof.** Let $(G, g)$ be a group of unknown order and $H$ a hash from
elements to primes. A non-membership proof for an element $x \notin S$ of a finite set $S$ is
$(b, \gamma)$, where $\gamma$ and $\delta$ are Bézout coefficients with
$\gamma E + \delta H(x) = 1$ for $E = \prod_{y \in S} H(y)$, and $b = g^{\delta}$. The formula
uses neither that $G$ is finite, nor that the values of $H$ are prime, nor that $x \notin S$,
nor the Bézout equation.

Source: J. Benaloh and M. de Mare, *One-Way Accumulators: A Decentralized Alternative to Digital
Signatures*, EUROCRYPT 1993, LNCS 765 (1994); J. Li, N. Li and R. Xue, *Universal Accumulators
with Efficient Nonmembership Proofs*, ACNS 2007, LNCS 4521 (2007); and [D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography*][boneh2023graduate] (not read; unverified). -/
def nonMembershipProof [_hG : Finite G] (g : G) (H : X → ℕ) (_hH : ∀ x, (H x).Prime)
    (S : Finset X) (x : X) (_hx : x ∉ S) (γ δ : ℤ)
    (_hγδ : γ * ∏ y ∈ S, (H y : ℤ) + δ * H x = 1) : G × ℤ :=
  (g ^ δ, γ)

/-- **Checking a non-membership proof.** Let $(G, g)$ be a group of unknown order and $H$ a hash
from elements to primes. A non-membership proof $(b, \gamma)$ for an element $x$ is checked
against an accumulator $c$ by $c^{\gamma} b^{H(x)} = g$. The check uses neither that $G$ is
finite nor that the values of $H$ are prime.

Source: J. Benaloh and M. de Mare, *One-Way Accumulators: A Decentralized Alternative to Digital
Signatures*, EUROCRYPT 1993, LNCS 765 (1994); J. Li, N. Li and R. Xue, *Universal Accumulators
with Efficient Nonmembership Proofs*, ACNS 2007, LNCS 4521 (2007); and [D. Boneh and V. Shoup,
*A Graduate Course in Applied Cryptography*][boneh2023graduate] (not read; unverified). -/
def VerifiesNonMembership [_hG : Finite G] (g : G) (H : X → ℕ) (_hH : ∀ x, (H x).Prime) (c : G)
    (x : X) (p : G × ℤ) : Prop :=
  c ^ p.2 * p.1 ^ H x = g

end Cslib.Crypto.PublicKey.Accumulator
