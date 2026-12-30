/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGDiagramConeDesc

/-! # The two components of descent from a DG module cone -/

open CategoryTheory MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleConeShiftModels
open CochainComplex CochainComplex.HomComplex
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

universe u
variable {k : Type u} [Field k] {C : DGCat k} {M N V : RightModule k C}
    (f : M ⟶ N) (Q : ModuleConeModel f) (b : N ⟶ V) (h : DGHom k (-1) M V)
    (boundary : dgDifferential k (-1) h = moduleCycle (f ≫ b)) (x : Cᵒᵖ) (r : ℤ)

/-- Restricting the descent along the given inclusion recovers the closed map. -/
example : (moduleComponent Q.inclusion x).f r ≫
    (moduleComponent (dg_diagram_cone_desc k C M N V f Q b h boundary).map x).f r =
      (moduleComponent b x).f r := by
  rw [(dg_diagram_cone_desc k C M N V f Q b h boundary).normalized,
    ← Category.assoc, Q.inclusion_eq, mappingCone.inr_f_descCochain_v, Cochain.ofHom_v]

/-- The shifted summand recovers the actual homotopy, with positive sign. -/
example : (mappingCone.inl (moduleComponent f x)).v (r + 1) r (by omega) ≫
    (Q.valueIso x).inv.f r ≫
      (moduleComponent (dg_diagram_cone_desc k C M N V f Q b h boundary).map x).f r =
    (DGFunctor.dgApp k (-1) x h : Cochain _ _ (-1)).v (r + 1) r (by omega) := by
  rw [(dg_diagram_cone_desc k C M N V f Q b h boundary).normalized,
    ← Category.assoc ((Q.valueIso x).inv.f r), ← HomologicalComplex.comp_f,
    Iso.inv_hom_id, HomologicalComplex.id_f, Category.id_comp, mappingCone.inl_v_descCochain_v]
