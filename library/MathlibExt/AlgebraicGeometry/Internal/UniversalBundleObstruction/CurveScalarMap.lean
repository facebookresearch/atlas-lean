/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.UniversalBundleObstruction.RegularRationalFunctions

@[expose] public noncomputable section

/-!
# Constants as rational functions on a scheme over a field
-/

namespace MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Matrix
open _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

attribute [local instance] Abelian.hasFiniteBiproducts

variable {Y : Scheme.{u}} [IsIntegral Y] {k : Type u} [Field k] (f : Y ⟶ Spec (.of k))

-- The constants as rational functions.
def kK : k →+* Y.functionField :=
  (@Scheme.germToFunctionField _ _ ⊤ ⟨⟨genericPoint Y, trivial⟩⟩).hom.comp (globalScalarMap f)

-- The rational function of a restricted scalar is the corresponding field constant.
theorem germ_res_globalScalarMap {O : Y.Opens} (hO : Nonempty O) (c : k) :
    @Scheme.germToFunctionField _ _ O hO (Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
      (globalScalarMap f c)) = kK f c :=
  @germToFunctionField_map _ _ _ _ hO le_top _

-- A constant in the function field is regular on every open.
theorem isRegularOn_kK (W : Y.Opens) (c : k) : IsRegularOn W (kK f c) := fun hW ↦
  ⟨Y.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (globalScalarMap f c),
    germ_res_globalScalarMap f hW c⟩

end MathlibExt.AlgebraicGeometry.CurveVectorBundles.Internal
