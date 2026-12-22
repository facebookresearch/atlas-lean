/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.KummerSequence
public import MathlibExt.RepresentationTheory.Homological.ContCohomology.DiscreteDivisible

/-! # The points of an elliptic curve as a discrete divisible Galois module

Let `W` be an elliptic curve over a field `K`. The points of `W` over `AlgebraicClosure K`, as the
discrete representation `W.galoisPoints` of `Field.absoluteGaloisGroup K`, are discrete divisible
for the set of all `m ≠ 0` (`TopRep.IsDiscreteDivisible`): every point has an open stabilizer, and
multiplication by every `m ≠ 0` is surjective on the points over an algebraically closed field, in
every characteristic. So the generic Kummer sequence `TopRep.kummerShortComplex` applies to
`W.galoisPoints`. The generic Kummer map `TopRep.kummerMap` and the Selmer sequence of
`TopRep.selmerGroup` apply too, under the further hypothesis
`[LocallyCompactSpace (Field.absoluteGaloisGroup K)]`, which instance search finds for perfect `K`
from `MathlibExt.FieldTheory.Galois.AbsoluteGaloisGroupTopology`.

The generic `m`-torsion `W.galoisPoints.torsionBy m` and the `m`-torsion points `W.galoisTorsion m`
have the same carrier, the `m`-torsion submodule of the points, with the subspace topology of the
discrete topology and the discrete topology. `WeierstrassCurve.galoisPointsTorsionByIso` is the
isomorphism between them that is the identity on elements, and it commutes with the two inclusions
(`WeierstrassCurve.galoisPointsTorsionByIso_hom_comp`).
-/

@[expose] public section

open CategoryTheory
open scoped WeierstrassCurve.Affine

universe u

namespace WeierstrassCurve

variable {K : Type u} [Field K] [DecidableEq (AlgebraicClosure K)] (W : WeierstrassCurve K)

/-- The points of an elliptic curve `W` over `K` with coordinates in `AlgebraicClosure K`, as the
discrete representation `W.galoisPoints` of `Field.absoluteGaloisGroup K`, are discrete divisible
for the set `{m | m ≠ 0}`: every point has an open stabilizer, and multiplication by every `m ≠ 0`
is surjective. -/
instance instIsDiscreteDivisibleGaloisPoints [W.IsElliptic] :
    W.galoisPoints.IsDiscreteDivisible {m | m ≠ 0} where
  isOpen_setOf_ρ_eq y :=
    (TopRep.ofDiscrete_isOpen_setOf_smul_eq_iff ℤ (Field.absoluteGaloisGroup K)
      (W.toAffine⁄(AlgebraicClosure K)).Point y).2
      (Affine.Point.isOpen_stabilizer_absoluteGaloisGroup y)
  nsmul_surjective m hm y := by
    obtain ⟨s, hs⟩ := (W.kummer_contShortExact (m := m) hm).exists_section
    exact ⟨s y, (natCast_zsmul (s y) m).symm.trans (hs y)⟩

/-- The isomorphism in `TopRep ℤ (Field.absoluteGaloisGroup K)` from the generic `m`-torsion
`W.galoisPoints.torsionBy m` of the group of nonsingular points (including the point at infinity)
of `W` over `AlgebraicClosure K` to the `m`-torsion points `W.galoisTorsion m` that is the identity
on elements: both have the `m`-torsion submodule of the points as carrier, with discrete
topologies. -/
noncomputable def galoisPointsTorsionByIso (m : ℕ) :
    W.galoisPoints.torsionBy m ≅ W.galoisTorsion m where
  hom := ConcreteCategory.ofHom (C := TopRep.{u} ℤ (Field.absoluteGaloisGroup K))
    ⟨⟨{ toFun := fun y => ⟨y.1, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl },
      continuous_of_discreteTopology⟩, fun _ => DFunLike.ext _ _ fun _ => rfl⟩
  inv := ConcreteCategory.ofHom (C := TopRep.{u} ℤ (Field.absoluteGaloisGroup K))
    ⟨⟨{ toFun := fun y => ⟨y.1, y.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl },
      continuous_of_discreteTopology⟩, fun _ => DFunLike.ext _ _ fun _ => rfl⟩
  hom_inv_id := TopRep.hom_ext (ContIntertwiningMap.ext (DFunLike.ext _ _ fun _ => rfl))
  inv_hom_id := TopRep.hom_ext (ContIntertwiningMap.ext (DFunLike.ext _ _ fun _ => rfl))

/-- The isomorphism `W.galoisPointsTorsionByIso m` commutes with the inclusions of the `m`-torsion
into the points: followed by the inclusion `W.toAffine.torsionTopRepι (AlgebraicClosure K) m` of
the `m`-torsion points, it is the inclusion `W.galoisPoints.torsionByι m` of the generic
`m`-torsion. -/
theorem galoisPointsTorsionByIso_hom_comp (m : ℕ) :
    (W.galoisPointsTorsionByIso m).hom ≫ W.toAffine.torsionTopRepι (AlgebraicClosure K) m =
      W.galoisPoints.torsionByι m :=
  TopRep.hom_ext (ContIntertwiningMap.ext (DFunLike.ext _ _ fun _ => rfl))

end WeierstrassCurve
