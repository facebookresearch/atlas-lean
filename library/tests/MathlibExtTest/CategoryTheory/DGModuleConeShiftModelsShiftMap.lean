/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGModuleConeShiftModelsShiftMap

/-! The shifted map is normalized pointwise, and in each degree it is the component of the
original map, transported along the value isomorphisms. -/

namespace MathlibExtTest.CategoryTheory.DGModuleConeShiftModelsShiftMap

open _root_.CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u

variable (k : Type u) [Field k] (C : DGCat k) (M N : RightModule k C) (f : M ⟶ N) (n : ℤ)
  (SM : ModuleShiftModel M n) (SN : ModuleShiftModel N n)

example (x : Cᵒᵖ) :
    moduleComponent (dg_diagram_module_shift_map k C M N f n SM SN).map x ≫ (SN.valueIso x).hom =
      (SM.valueIso x).hom ≫ (moduleComponent f x)⟦n⟧' :=
  (dg_diagram_module_shift_map k C M N f n SM SN).normalized x

example (x : Cᵒᵖ) (r : ℤ) :
    (moduleComponent (dg_diagram_module_shift_map k C M N f n SM SN).map x).f r ≫
      (SN.valueIso x).hom.f r =
      (SM.valueIso x).hom.f r ≫ (moduleComponent f x).f (r + n) := by
  rw [← HomologicalComplex.comp_f, (dg_diagram_module_shift_map k C M N f n SM SN).normalized x,
    HomologicalComplex.comp_f, CochainComplex.shiftFunctor_map_f']

end MathlibExtTest.CategoryTheory.DGModuleConeShiftModelsShiftMap
