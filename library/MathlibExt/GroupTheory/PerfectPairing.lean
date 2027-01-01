/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Instances

/-!
# Perfect pairings of abelian groups

A bilinear pairing `A × B → C` of abelian groups is written in curried form, as a homomorphism
`A →* B →* C`, where the homomorphisms `B →* C` form a group under the pointwise product.
Mathlib's `LinearMap.IsPerfPair` is the corresponding notion for pairings of modules with values
in the base ring; here the values lie in any abelian group. The additive version is generated
with `to_additive`.
-/

@[expose] public section

namespace MonoidHom

/-- A bilinear pairing `A × B → C` of abelian groups, given as a homomorphism `e : A →* B →* C`,
is *perfect* if the homomorphisms `a ↦ (b ↦ e a b)` from `A` to `B →* C` and `b ↦ (a ↦ e a b)`
from `B` to `A →* C` are both bijective, that is, isomorphisms of groups for the pointwise
product on `B →* C` and `A →* C`.

Source: P. Bruin, "The Tate pairing for Abelian varieties over finite fields", Journal de
Théorie des Nombres de Bordeaux 23(2):323–328 (2011), doi:10.5802/jtnb.764, Section 2, opening
paragraph (p. 2 in the author's version). -/
@[to_additive /-- A bilinear pairing `A × B → C` of additive abelian groups, given as a
homomorphism `e : A →+ B →+ C`, is *perfect* if the homomorphisms `a ↦ (b ↦ e a b)` from `A` to
`B →+ C` and `b ↦ (a ↦ e a b)` from `B` to `A →+ C` are both bijective, that is, isomorphisms of
groups for the pointwise sum on `B →+ C` and `A →+ C`. -/]
def IsPerfectPairing {A B C : Type*} [CommGroup A] [CommGroup B] [CommGroup C]
    (e : A →* B →* C) : Prop :=
  Function.Bijective e ∧ Function.Bijective e.flip

end MonoidHom
