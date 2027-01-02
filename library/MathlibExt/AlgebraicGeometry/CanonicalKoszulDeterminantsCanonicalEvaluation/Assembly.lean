/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants

/-!
# Scalar extension of the ordered term assembly

Given determinant sources for scalar extension and a fixed termwise assembly of bounded
finite-projective complexes, every ring map induces an assembly on the chosen scalar
presentations. Its action on original term vectors is the ordered sum of the prescribed
semilinear component maps.
-/

set_option autoImplicit false
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MathlibExt.AlgebraicGeometry BoundedProjectiveDeterminants GlobalBoundedDeterminantModels
open MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants BoundedScalarDeterminants
open scoped TensorProduct ChangeOfRings

namespace MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction

variable (derived : AffineDerivedCoefficientModules.HasDerivedScalarExtensions.{0})
  (projective : ∀ R : CommRingCat.{0}, ProjectiveSources R)
  (I : DeterminantSources) {R S : CommRingCat.{0}} (h : R ⟶ S)
  {m : ℕ} (Q : Finset (Fin m) → BoundedProjectiveDeterminants.Complex R)

/-- The chosen scalar presentation identifies the extended original term with the new term. -/
def componentIso (C : BoundedProjectiveDeterminants.Complex R) (i : ℤ) :
    (ModuleCat.extendScalars h.hom).obj (C.cochain.X i) ≅ (I.scalar h C).target.cochain.X i :=
  ((HomologicalComplex.eval _ _ i).mapIso (I.scalar h C).cochain).symm

/-- Scalar extension of a binary product as the product of the scalar extensions. -/
def splitProd (M N : ModuleCat.{0} R) :
    (ModuleCat.extendScalars h.hom).obj (ModuleCat.of R (M × N)) ≅
      ModuleCat.of S ((ModuleCat.extendScalars h.hom).obj M × (ModuleCat.extendScalars h.hom).obj
        N) := by
  letI hAlg := h.hom.toAlgebra
  exact (TensorProduct.prodRight R S S M N).toModuleIso

/-- The scalar-extension isomorphism for the ordered sum of a list of shifted subset terms. -/
def sumIso (i : ℤ) : (ss : List (Finset (Fin m))) →
    (ModuleCat.extendScalars h.hom).obj (sumTerms R Q i ss) ≅
      sumTerms S (scalarFamily I h Q) i ss
  | [] => by
    letI hAlg := h.hom.toAlgebra
    have hZero : Subsingleton (sumTerms R Q i []) := inferInstanceAs (Subsingleton PUnit)
    have hZero' : Subsingleton (sumTerms S (scalarFamily I h Q) i []) := inferInstanceAs
        (Subsingleton PUnit)
    let X := (ModuleCat.extendScalars h.hom).obj (sumTerms R Q i [])
    have hX : Subsingleton X := inferInstanceAs (Subsingleton (S ⊗[R] (sumTerms R Q i [])))
    exact (LinearEquiv.ofSubsingleton (R := S) X (sumTerms S (scalarFamily I h Q) i [])).toModuleIso
  | t :: ss =>
    splitProd h _ _ ≪≫ ((componentIso derived I h (Q t) (i - subsetDegree
      t)).toLinearEquiv.prodCongr
      (sumIso i ss).toLinearEquiv).toModuleIso

/-- On vectors from the original sum, the scalar isomorphism applies the prescribed component
maps. -/
theorem sumIso_on_vector (i : ℤ) (ss : List (Finset (Fin m))) (x : sumTerms R Q i ss) :
    (sumIso derived I h Q i ss).hom
      (DeterminantScalarTensorModels.vector h (sumTerms R Q i ss) x) = sumScalarMap I h Q i
        ss x := by
  induction ss with
  | nil => exact Subsingleton.elim (α := PUnit) _ _
  | cons t ss ih =>
    apply Prod.ext
    · rfl
    · exact ih x.2

/-- Extend a term assembly along a ring map, with its value fixed on every original vector. -/
def localizedAssembly (C : BoundedProjectiveDeterminants.Complex R) (T : TermAssembly R C Q) :
    LocalizedAssembly I h Q C T where
  termIso i := (componentIso derived I h C i).symm ≪≫
    (ModuleCat.extendScalars h.hom).mapIso (T.termIso i) ≪≫ sumIso derived I h Q i (subsets m)
  normalized i x := by
    let e := componentIso derived I h C i
    have he : e.hom (DeterminantScalarTensorModels.vector h _ x) = component h C
        (I.scalar h C) i x := rfl
    rw [← he]
    change (sumIso derived I h Q i (subsets m)).hom
      ((ModuleCat.extendScalars h.hom).map (T.termIso i).hom (e.inv (e.hom _))) = _
    rw [CategoryTheory.Iso.hom_inv_id_apply]
    exact sumIso_on_vector derived I h Q i (subsets m) ((T.termIso i).hom x)

end MathlibExt.AlgebraicGeometry.CanonicalKoszulDeterminants.Construction
