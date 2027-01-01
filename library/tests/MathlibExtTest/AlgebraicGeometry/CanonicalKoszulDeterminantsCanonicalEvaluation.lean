/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminantsCanonicalEvaluation

/-!
# Tests for canonical evaluation

For a bounded acyclic finite-projective complex with the supplied determinant sources and fixed
subset-term assembly, the constructed evaluation has the unique value among evaluations with
those data. Its torsion is normalized on its principal cover, and its comparison is normalized
for arbitrary ring maps, scalar tensor data and free subset bases.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory MathlibExt.AlgebraicGeometry
open BoundedProjectiveDeterminants GlobalBoundedDeterminantModels CanonicalKoszulDeterminants
open WantedExt.AlgebraicGeometry.CanonicalKoszulDeterminants

variable (derived : AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0})
  (projective : ∀ A : CommRingCat.{0}, ProjectiveSources A)
  (R : CommRingCat.{0}) (I : DeterminantSources) (C : BoundedProjectiveDeterminants.Complex R)
  (m : ℕ) (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)
  (T : TermAssembly R C Q) (ac : ∀ i : ℤ, Function.Surjective (boundaryMap R C i))

include ac in
example : ∃! v : pairingObject R Q, ∃ E : CanonicalEvaluation I Q C T, E.value = v := by
  let E := canonicalEvaluation R I C m Q T ac
  refine ⟨E.value, ⟨E, rfl⟩, ?_⟩
  rintro v ⟨F, rfl⟩
  exact evaluation_independent R I C m Q T F E

example : let E := canonicalEvaluation R I C m Q T ac
    ∀ c : E.freeCover.index,
      (I.comparison (E.freeCover.map c) C).comparison.hom
          (DeterminantScalarTensorModels.vector (E.freeCover.map c) _ E.torsion) =
        acyclicTorsion _ _ (E.freeCover.adaptedBases c) := by
  intro E c
  exact E.torsion_normalized _ _

example {A : CommRingCat.{0}} (h : R ⟶ A) (V : DeterminantScalarTensorModels.ScalarTensorSources h)
    (B : FreeSubsetBases A (scalarFamily I h Q)) :
    let E := canonicalEvaluation R I C m Q T ac
    (localizedComparison I Q C E.comparison V).hom
        (assembledVector A (I.scalar h C).target (scalarFamily I h Q) (E.exact h)
          (E.assembly h).toTermAssembly B) =
      pairingVector A (scalarFamily I h Q) B (subsets m) := by
  intro E
  exact E.comparison_normalized h V B
