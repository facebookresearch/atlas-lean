/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
public import MathlibExt.AlgebraicGeometry.DerivedClassicalComplexComparisonClassicalOrdinaryCoefficientSource

/-!
# Moore normalization of constant coefficient rings

For any shuffle model over `ℤ` and any commutative ring `A`, including the zero ring,
the coefficient map identifies degree zero of the normalization of the constant ring with `A`
as a `ℤ`-module. All other cochain terms vanish.
-/

public noncomputable section
namespace MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels

open _root_.CategoryTheory
open OrdinarySchemeModuleFamilies SimplicialAlgebraGeometry
open MathlibExt.AlgebraicTopology.SimplicialAlgebraShuffle

/-- In every shuffle algebra model, the normalization of the constant simplicial commutative ring
on `A` is `A` in degree zero via the coefficient map, and zero in all other degrees.
This includes the zero ring. -/
@[expose] noncomputable def ordinary_constant_ring_source (A : OrdinaryAlgebras)
    (N : ShuffleAlgebraFunctor ℤ) : ConstantRingSource A N := by
  let C := classical_ordinary_coefficient_source ℤ N A
  let intIso : (toModules ℤ).obj A ≅ ModuleCat.of ℤ A :=
    (AddEquiv.refl (A : Type)).toIntLinearEquiv.toModuleIso
  exact
    { degree_zero := C.degreeZero.toModuleIso ≪≫ intIso
      coefficient_zero := fun a ↦ (C.degreeZero_eq a).symm
      off_zero := C.otherDegrees }

end MathlibExt.AlgebraicGeometry.OrdinaryConstantCoefficientModels
