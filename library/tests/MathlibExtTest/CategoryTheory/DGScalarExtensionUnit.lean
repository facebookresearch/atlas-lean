/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGScalarExtensionUnit

/-!
# Tests for the unit of derived extension of scalars

The comparison of coinduced modules precomposes with the functor. It is a quasi-isomorphism for the
identity functor, and so is the unit of any extension of scalars along the identity.
-/

open CategoryTheory Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGScalarExtensionModels
open MathlibExt.CategoryTheory.DGCoinducedModule
open MathlibExt.CategoryTheory.DGScalarExtensionUnit
open MathlibExt.CategoryTheory.DGModuleConeShiftModels (moduleCycle)

universe u

namespace MathlibExtTest.CategoryTheory.DGScalarExtensionUnit

variable {k : Type u} [CommRing k] {C : DGCat k}

private theorem quasiIso_map_id (c y : C) : QuasiIso ((𝟙 C : C ⟶ C).map c y) :=
  inferInstanceAs (QuasiIso (𝟙 (dgHomComplex k c y)))

example (c : C) (J : Cochains k) [J.IsKInjective] (x : Cᵒᵖ) :
    QuasiIso (moduleComponent (restrictCoinduced (𝟙 C) c J) x) :=
  have := quasiIso_map_id c x.unop
  quasiIso_restrictCoinduced (𝟙 C) c J x

/-- The hypotheses of the comparison theorem hold for the identity functor. -/
example (c : C) (R : RestrictionModel (𝟙 C)) (S : ExtensionModel (𝟙 C) R) (M : DGDerivedModules k C)
    (u : M.obj ⟶ R.functor.obj (S.functor.obj M).obj) (hu : moduleCycle u = S.unit M) :
    QuasiIso (moduleComponent u (op c)) :=
  quasiIso_unit (𝟙 C) c R S M (quasiIso_map_id c) u hu

end MathlibExtTest.CategoryTheory.DGScalarExtensionUnit
