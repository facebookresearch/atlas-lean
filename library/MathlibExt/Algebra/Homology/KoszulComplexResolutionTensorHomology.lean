/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module
public import MathlibExt.Algebra.Homology.KoszulComplexCoefficientExact

/-!
# Tensor homology from two resolutions identified with Koszul families

Two projective resolutions of the same module, each identified with a
finite-family Koszul complex, give the same tensor-coefficient homology
for every coefficient module and every degree.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped TensorProduct
universe u

namespace ModuleCat

/-- Two native resolutions of the same actual coefficient give identical tensor homology, retaining both complexes. -/
def projectiveResolutionTensorFamilyHomologyIso
    {R : Type u} [CommRing R] {X : ModuleCat.{u} R}
    (P Q : ProjectiveResolution X) {n m : ℕ} (a : Fin n → R) (b : Fin m → R)
    (eP : P.complex ≅ KoszulComplex.familyComplex R a)
    (eQ : Q.complex ≅ KoszulComplex.familyComplex R b)
    (N : ModuleCat.{u} R) (q : ℕ) :
    (KoszulComplex.familyTensorCoefficientComplex R a N).homology q ≅
      (KoszulComplex.familyTensorCoefficientComplex R b N).homology q := by
  let T := (tensoringLeft (ModuleCat.{u} R)).obj N
  have hT : KoszulComplex.coefficientTensorFunctor R N = T :=
    KoszulComplex.coefficientTensorFunctor_sameUniverse R N
  exact (show (KoszulComplex.familyTensorCoefficientComplex R a N).homology q ≅ _ from by
      simpa only [KoszulComplex.familyTensorCoefficientComplex, hT, HomologicalComplex.homologyFunctor_obj] using!
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) q).mapIso
          ((T.mapHomologicalComplex (ComplexShape.down ℕ)).mapIso eP.symm)) ≪≫
    (P.isoLeftDerivedObj T q).symm ≪≫ Q.isoLeftDerivedObj T q ≪≫
    (show _ ≅ (KoszulComplex.familyTensorCoefficientComplex R b N).homology q from by
      simpa only [KoszulComplex.familyTensorCoefficientComplex, hT, HomologicalComplex.homologyFunctor_obj] using!
        (HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.down ℕ) q).mapIso
          ((T.mapHomologicalComplex (ComplexShape.down ℕ)).mapIso eQ))

end ModuleCat
