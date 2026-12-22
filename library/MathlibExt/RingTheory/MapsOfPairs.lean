/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.RingTheory.Ideal.Defs

/-!
# Maps of rings with chosen ideals

A pair `RingIdealPair` bundles a commutative ring with identity and an ideal of it, and a map of
pairs `RingIdealPair.Hom` is a unital ring homomorphism that sends the chosen ideal of the source
into the chosen ideal of the target.

## Implementation notes

A pair bundles its ring as a type in universe `u` carrying Mathlib's `CommRing` structure, whose
multiplication has an identity $1$, so a pair is a term of `Type (u + 1)`; its ideal may be any
ideal of the ring, including $0$ and the whole ring. A map of pairs is a ring homomorphism
`→+*`, and Mathlib's ring homomorphisms preserve $1$, so they are the unital ones. The rings of
the source and the target of a map of pairs may lie in different universes. The condition on a
map of pairs is containment of the image of the source's ideal in the target's ideal, not
equality with it.

## References

* [The Stacks Project, *More on Algebra*][stacks-project] (not read; unverified)
-/

@[expose] public section

universe u v

namespace MathlibExt.RingTheory

/-- **Pair of a ring and an ideal.** A pair $(A, I)$ consists of a commutative ring $A$ with
identity and an ideal $I$ of $A$. The ideal may be any ideal of the ring, including $0$ and the
whole ring.

Source: [The Stacks Project, *More on Algebra* (§15.11, Tag 09XD, opening paragraph) (not read;
unverified)][stacks-project]. -/
structure RingIdealPair : Type (u + 1) where
  /-- The commutative ring $A$ of the pair. -/
  carrier : Type u
  /-- The commutative ring structure on `carrier`, with its identity. -/
  [instCommRing : CommRing carrier]
  /-- The chosen ideal $I$ of the ring. -/
  ideal : Ideal carrier

attribute [instance] RingIdealPair.instCommRing

/-- **Map of pairs.** A map of pairs $(A, I) \to (B, J)$ is a unital ring homomorphism
$f : A \to B$ with $f(x) \in J$ for every $x \in I$: the image of $I$ is contained in $J$, and
need not equal it.

Source: [The Stacks Project, *More on Algebra* (§15.11, Tag 09XD, opening paragraph) (not read;
unverified)][stacks-project]. -/
structure RingIdealPair.Hom (P : RingIdealPair.{u}) (Q : RingIdealPair.{v}) : Type (max u v) where
  /-- The underlying unital ring homomorphism $f : A \to B$. -/
  toRingHom : P.carrier →+* Q.carrier
  /-- Each element of the chosen ideal of the source maps into the chosen ideal of the target. -/
  map_mem : ∀ x ∈ P.ideal, toRingHom x ∈ Q.ideal

end MathlibExt.RingTheory
