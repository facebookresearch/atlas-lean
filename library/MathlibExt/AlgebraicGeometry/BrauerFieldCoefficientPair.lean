/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BrauerInteroperability

/-!
# The coefficient pair of a field extension

For a field extension $L/K$ with compatible algebraic closures, the algebra map
$\bar K \to \bar L$ sends the separable closure of $K$ into the separable closure of $L$, and the
induced embedding is equivariant along the restriction map of absolute Galois groups. This is the
coefficient pair (`FieldCoefficientPair`) that field restriction of Brauer classes uses.
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted

open _root_.AlgebraicGeometry.BrauerInteroperability

/-- Construct the unit embedding compatible with the actual closure-induced group map. -/
@[nolint defsWithUnderscore]
def source_field_coefficient_pair (K L : Type) [Field K] [Field L]
    [Algebra K L] [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
    [IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L)] :
    FieldCoefficientPair (K := K) L (Field.absoluteGaloisGroup.mapOfAlgebra K L) where
  embedding :=
    ((algebraMap (AlgebraicClosure K) (AlgebraicClosure L)).comp
      (separableClosure K (AlgebraicClosure K)).val.toRingHom).codRestrict
      (separableClosure L (AlgebraicClosure L)) fun x => by
        rw [RingHom.comp_apply, mem_separableClosure_iff]
        have hx : IsSeparable K (x : AlgebraicClosure K) := mem_separableClosure_iff.mp x.2
        have hy : IsSeparable K
            (algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (x : AlgebraicClosure K)) := by
          unfold IsSeparable
          rw [show algebraMap (AlgebraicClosure K) (AlgebraicClosure L) (x : AlgebraicClosure K) =
              IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L)
                (x : AlgebraicClosure K) from rfl,
            minpoly.algHom_eq _ (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)).injective]
          exact hx
        exact hy.tower_top L
  base a := Subtype.ext <| by
    change algebraMap (AlgebraicClosure K) (AlgebraicClosure L)
        (algebraMap K (AlgebraicClosure K) a) =
      algebraMap L (AlgebraicClosure L) (algebraMap K L a)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  equivariant g u := Subtype.ext <|
    AlgEquiv.restrictNormal_commutes
      (AlgEquiv.restrictScalars K (show AlgebraicClosure L ≃ₐ[L] AlgebraicClosure L from g))
      (AlgebraicClosure K) (u : AlgebraicClosure K)

end WantedExt.AlgebraicGeometry.BrauerInteroperabilityWanted
