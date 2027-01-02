/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
import MathlibExt.FieldTheory.Galois.AbsoluteGaloisGroupTopology

/-!
# Compactness of the absolute Galois group

Pass to the perfect closure of the base field. Its absolute Galois group is compact, and
restriction is a continuous surjection: an automorphism over the base fixes every purely
inseparable element.
-/

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

private theorem restriction_surjective (K P : Type) [Field K] [Field P]
    [Algebra K P] [IsPurelyInseparable K P]
    [Algebra (AlgebraicClosure K) (AlgebraicClosure P)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure P)] :
    Function.Surjective (Field.absoluteGaloisGroup.mapOfAlgebra K P) := by
  intro σ
  change Gal(AlgebraicClosure K/K) at σ
  let τ := σ.liftNormal (AlgebraicClosure P)
  let j := IsScalarTower.toAlgHom K P (AlgebraicClosure P)
  have h : τ.toAlgHom.comp j = j := Subsingleton.elim _ _
  let υ : Field.absoluteGaloisGroup P :=
    { τ.toRingEquiv with commutes' := fun x ↦ DFunLike.congr_fun h x }
  refine ⟨υ, ?_⟩
  change τ.restrictNormal (AlgebraicClosure K) = σ
  exact AlgEquiv.restrict_liftNormal (AlgebraicClosure P) σ

/-- The absolute Galois group of every field $K$, with its Krull topology, is compact. -/
public theorem source_absolute_galois_compact (K : Type) [Field K] :
    CompactSpace (Field.absoluteGaloisGroup K) := by
  let P := ↥(perfectClosure K (AlgebraicClosure K))
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure P := IsAlgClosed.lift
  let := i.toAlgebra
  exact Function.Surjective.compactSpace (Field.absoluteGaloisGroup.mapOfAlgebra K P).continuous
    (restriction_surjective K P)

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
