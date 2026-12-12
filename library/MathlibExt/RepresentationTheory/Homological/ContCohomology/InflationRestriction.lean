/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Inflation and restriction for continuous cohomology

For a topological group `G`, a topological representation `A` of `G` over a commutative
topological ring `k` and a subgroup `H` of `G` (with the subspace topology), this file defines

* `TopRep.quotientToInvariants A H`, for `H` normal: the topological representation of `G ⧸ H` on
  the `H`-invariants `A^H` of `A`, with the subspace topology. Its underlying representation is
  Mathlib's `Representation.quotientToInvariants`
  (`TopRep.toRepresentation_quotientToInvariants`);
* `ContinuousCohomology.restriction H A n : Hⁿ(G, A) ⟶ Hⁿ(H, A)`, the map of continuous
  cohomology induced by the compatible pair of the inclusion `H → G` and the identity of `A`;
* `ContinuousCohomology.inflation H A n : Hⁿ(G ⧸ H, A^H) ⟶ Hⁿ(G, A)`, for `H` normal, the map
  induced by the compatible pair of the projection `G → G ⧸ H` and the inclusion `A^H → A`.

Both are instances of Mathlib's `ContinuousCohomology.map`, the map induced by a compatible pair.
They are not named `res` and `inf`, so that Mathlib's `TopRep.res` is not shadowed inside
`namespace ContinuousCohomology` under `open TopRep`.

## References

* R. Sharifi, *Group and Galois Cohomology*, lecture notes, Definition 1.8.6 (restriction and
  inflation as the maps induced by the compatible pairs `(e, id_A)` and `(q, ι)`) and
  Definition 2.2.17 with the paragraph after it (the same maps for profinite groups).
-/

@[expose] public section

set_option autoImplicit false

universe u v

open CategoryTheory

namespace TopRep

variable {k : Type u} [CommRing k] [TopologicalSpace k] {G : Type v} [Group G]

-- For a normal subgroup `H` of `G` and a topological representation `A` of `G`, the
-- topological representation of `G ⧸ H` on the `H`-invariants `A^H` of `A`, with the subspace
-- topology: the class of `g` acts by the restriction of `A.ρ g` to `A^H`. Its underlying
-- representation is Mathlib's `Representation.quotientToInvariants`
-- (`TopRep.toRepresentation_quotientToInvariants`).
noncomputable def quotientToInvariants (A : TopRep k G) (H : Subgroup G) [H.Normal] :
    TopRep k (G ⧸ H) :=
  TopRep.of (X := Representation.invariants (A.ρ.toRepresentation.comp H.subtype)) <|
    ContRepresentation.ofMonoidHom <| QuotientGroup.lift H
      { toFun := fun g ↦ (A.ρ g).restrict fun _ hx ↦
          Representation.le_comap_invariants A.ρ.toRepresentation H g hx
        map_one' := by
          ext x
          simp
        map_mul' := fun g h ↦ by
          ext x
          exact (A.ρ.apply_apply g h x).symm }
      fun s hs ↦ by
        ext x
        exact congrArg Subtype.val (Subtype.ext (x.2 ⟨s, hs⟩))

-- The underlying representation of `A^H` is Mathlib's `Representation.quotientToInvariants`.
theorem toRepresentation_quotientToInvariants (A : TopRep k G) (H : Subgroup G) [H.Normal] :
    (A.quotientToInvariants H).ρ.toRepresentation =
      A.ρ.toRepresentation.quotientToInvariants H := by
  ext g x
  rfl

end TopRep

namespace ContinuousCohomology

variable {k : Type u} [CommRing k] [TopologicalSpace k]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- Restriction: for a subgroup `H` of `G` (with the subspace topology), the map
-- `Hⁿ(G, A) ⟶ Hⁿ(H, A)` of continuous cohomology induced by the compatible pair of the inclusion
-- `H → G` and the identity of `A`.
noncomputable def restriction (H : Subgroup G) (A : TopRep k G) (n : ℕ) :
    continuousCohomology n A ⟶ continuousCohomology n (TopRep.res H.subtype A) :=
  map ⟨H.subtype, continuous_subtype_val⟩ (𝟙 _) n

-- Inflation: for a normal subgroup `H` of `G`, the map `Hⁿ(G ⧸ H, A^H) ⟶ Hⁿ(G, A)` of
-- continuous cohomology induced by the compatible pair of the projection `G → G ⧸ H` and the
-- inclusion `A^H → A` (`TopRep.quotientToInvariants`).
noncomputable def inflation (H : Subgroup G) [H.Normal] (A : TopRep k G) (n : ℕ) :
    continuousCohomology n (A.quotientToInvariants H) ⟶ continuousCohomology n A :=
  map ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
    (TopRep.ofHom ⟨Submodule.subtypeL
      (Representation.invariants (A.ρ.toRepresentation.comp H.subtype)), fun _ ↦ by
        ext
        rfl⟩) n

end ContinuousCohomology

end
