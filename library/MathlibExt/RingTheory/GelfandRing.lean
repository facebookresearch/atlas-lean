/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Maximal

/-!
# Gelfand rings

A commutative ring is a Gelfand ring when every prime ideal lies in exactly one maximal ideal
(`IsGelfandRing`).

## References

* [F. Couchot, *Indecomposable modules and Gelfand rings* (§1, first paragraph, p. 2)
  (not read; unverified)][couchot2007indecomposable]
-/

@[expose] public section

set_option autoImplicit false

/-- **Gelfand ring.** A commutative ring $R$ with identity is a *Gelfand ring* when for every
prime ideal $P$ of $R$ there is exactly one maximal ideal $M$ of $R$ with $P \subseteq M$.

Source: [F. Couchot, *Indecomposable modules and Gelfand rings* (§1, first paragraph, p. 2)
(not read; unverified)][couchot2007indecomposable]. -/
class IsGelfandRing (R : Type*) [CommRing R] : Prop where
  /-- Every prime ideal lies in exactly one maximal ideal. -/
  existsUnique_isMaximal_le : ∀ P : Ideal R, P.IsPrime → ∃! M : Ideal R, M.IsMaximal ∧ P ≤ M
