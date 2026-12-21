/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGModuleConeShiftModelsShiftedModuleMap

/-!
# Tests for the module map of a closed homogeneous map into the shifted module

Read off the defining component formula of the constructed map, and check that it is a closed
degree-zero map (its components are cochain maps).
-/

namespace MathlibExtTest.CategoryTheory.DGModuleConeShiftModelsShiftedModuleMap

open _root_.CategoryTheory
open CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u

variable (k : Type u) [Field k] (C : DGCat k) (M N : RightModule k C) (n : ℤ)
  (a : DGHom k n M N) (h : dgDifferential k n a = 0) (S : ModuleShiftModel N n)

example (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (shifted_dg_module_map k C M N n a h S).map x).f r ≫
      (S.valueIso x).hom.f r ≫
      ((N.toEnrichedFunctor.obj x).shiftFunctorObjXIso n r (r + n) rfl).hom =
      (DGFunctor.dgApp k n x a : Cochain _ _ n).v r (r + n) rfl :=
  (shifted_dg_module_map k C M N n a h S).component_eq x r

example (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (shifted_dg_module_map k C M N n a h S).map x).f r ≫
      (S.module.toEnrichedFunctor.obj x).d r (r + 1) =
      (M.toEnrichedFunctor.obj x).d r (r + 1) ≫
        (moduleComponent (shifted_dg_module_map k C M N n a h S).map x).f (r + 1) :=
  (moduleComponent (shifted_dg_module_map k C M N n a h S).map x).comm r (r + 1)

end MathlibExtTest.CategoryTheory.DGModuleConeShiftModelsShiftedModuleMap
