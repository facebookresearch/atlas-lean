/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SmallEtaleLocallyConstantNaturality

/-!
# Tests for the naturality of the constant sheaf on the small étale site
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.SmallEtaleLocallyConstantNaturality

open CategoryTheory _root_.AlgebraicGeometry

/-- In main's étale coefficients, the identification of a constant sheaf with the sheaf of locally
constant functions is natural in the coefficient group. -/
example (X : Scheme.{0}) (M M' : Type) [AddCommGroup M] [AddCommGroup M']
    (f : ModuleCat.of (ULift.{1} ℤ) (ULift.{1} M) ⟶ ModuleCat.of (ULift.{1} ℤ) (ULift.{1} M')) :
    (constantSheaf X.smallEtaleTopology (ModuleCat.{1} (ULift.{1} ℤ))).map f ≫
        (Scheme.Etale.constantSheafIsoLocallyConstantModule X (ULift.{1} ℤ) M').hom =
      (Scheme.Etale.constantSheafIsoLocallyConstantModule X (ULift.{1} ℤ) M).hom ≫
        Scheme.Etale.locallyConstantModuleSheafMap X f :=
  Scheme.Etale.constantSheafIsoLocallyConstantModule_hom_naturality X f

/-- In universe `0`, the identification of a constant sheaf of types with the sheaf of locally
constant functions restricts to the constant-function map. -/
example (X : Scheme.{0}) (N : Type) :
    toSheafify X.smallEtaleTopology _ ≫ (Scheme.Etale.constantSheafIsoLocallyConstant X N).hom.hom =
      Scheme.Etale.constToLocallyConstant X N :=
  Scheme.Etale.toSheafify_comp_constantSheafIsoLocallyConstant_hom X N

/-- The combined statement, read off for main's étale coefficients `R = ULift ℤ`: the item for
an `R`-linear map `f : M → M'` gives the naturality square and the componentwise description
`s ↦ f ∘ s`. -/
example (X : Scheme.{0}) (N M M' : Type) [AddCommGroup M] [AddCommGroup M']
    (f : M →ₗ[ULift.{1} ℤ] M') (U : X.Etaleᵒᵖ)
    (s : (Scheme.Etale.locallyConstantModulePresheaf X (ULift.{1} ℤ) M).obj U) :
    ((Scheme.Etale.locallyConstantModuleSheafMap X
        (ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap ∘ₗ f ∘ₗ
          ULift.moduleEquiv.toLinearMap))).hom.app U s).down = s.down.map f :=
  ((Scheme.Etale.constantSheafIsoLocallyConstant_spec X (ULift.{1} ℤ) M N).2.2.2.2 M' f).2 U s

/-- The first item of the combined statement: on each `U`, the isomorphism with the functor of
points of the constant scheme is the inverse of `constantHomEquiv`. -/
example (X : Scheme.{0}) (N : Type) (U : X.Etaleᵒᵖ) (s : LocallyConstant U.unop.left N) :
    (Scheme.Etale.locallyConstantPresheafIso X N).hom.app U s =
      (Scheme.constantHomEquiv X N ((Scheme.Etale.forget X).obj U.unop)).symm s :=
  (Scheme.Etale.constantSheafIsoLocallyConstant_spec X (ULift.{1} ℤ) PUnit N).1.2 U s

end MathlibExtTest.AlgebraicGeometry.SmallEtaleLocallyConstantNaturality
