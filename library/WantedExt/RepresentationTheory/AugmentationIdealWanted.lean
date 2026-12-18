/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public noncomputable section

namespace WantedExt.RepresentationTheory.AugmentationIdeal

/-- **Augmentation ideal of a group algebra.** Let `G` be a group and `R` a commutative ring.
The augmentation `ε : R[G] → R` of the group algebra `R[G]` is the ring homomorphism sending
`∑_{g ∈ G} a_g g` to `∑_{g ∈ G} a_g`. The augmentation ideal `I_G` is its kernel, the ideal of
elements with coefficient sum zero.

Sources: Peter Webb, *A Course in Finite Group Representation Theory*, author's prepublication
version of 23 February 2016, §6.3, paragraph preceding Proposition 6.3.3, p. 92,
https://www-users.cse.umn.edu/~webb/RepBook/RepBookLatex.pdf. -/
public def_wanted augmentationIdeal (G : Type*) [Group G] (R : Type*) [CommRing R] :
    {p : (MonoidAlgebra R G →+* R) × Ideal (MonoidAlgebra R G) //
      (∀ x, p.1 x = x.coeff.sum (fun _ a ↦ a)) ∧
      p.2 = RingHom.ker p.1 ∧
      (∀ x, x ∈ p.2 ↔ x.coeff.sum (fun _ a ↦ a) = 0)}

end WantedExt.RepresentationTheory.AugmentationIdeal
