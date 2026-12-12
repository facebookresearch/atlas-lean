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

end MathlibExtTest.AlgebraicGeometry.SmallEtaleLocallyConstantNaturality
