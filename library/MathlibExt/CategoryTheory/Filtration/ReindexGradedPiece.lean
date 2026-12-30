/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Filtration.GradedPieceFunctor

/-!
# Original graded coefficients under filtration reindexing

An actual functor on the index categories reindexes the native filtration
and its original coefficient maps. The original underlying object and map
are retained. Composition with the native cokernel functor identifies its
graded pieces with the grades of the original mapped index arrows.

This is a natural isomorphism of grade functors, with the original quotient
projection as characteristic equation. No new filtration object, total,
graded-piece isomorphism hypothesis or product preservation is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits

universe uC vC uI vI uJ vJ

namespace CategoryTheory.FilteredObject

variable {C : Type uC} [Category.{vC} C]
    {I : Type uI} [Category.{vI} I] {J : Type uJ} [Category.{vJ} J]

/-- An actual index functor reindexes the original native filtered object and coefficient. -/
def reindexFunctor (T : J ⥤ I) : FilteredObject C I ⥤ FilteredObject C J where
  obj F :=
    { X := F.X
      filtration.toMonoOver := T ⋙ F.filtration.toMonoOver }
  map f :=
    { hom := f.hom
      natTrans := Functor.whiskerLeft T f.natTrans
      comm j := f.comm (T.obj j) }
  map_id F := by
    apply FilteredObject.hom_ext
    rfl
  map_comp f g := by
    apply FilteredObject.hom_ext
    rfl

/-- Reindexing retains the exact original underlying object. -/
@[simp]
theorem reindexFunctor_obj_X (T : J ⥤ I) (F : FilteredObject C I) :
    ((reindexFunctor T).obj F).X = F.X := rfl

/-- Reindexing retains the exact original underlying coefficient map. -/
@[simp]
theorem reindexFunctor_map_hom (T : J ⥤ I) {F G : FilteredObject C I} (f : F ⟶ G) :
    ((reindexFunctor T).map f).hom = f.hom := rfl

variable [HasZeroMorphisms C] [HasCokernels C]

/-- Native cokernels identify reindexed grades with the original mapped-arrow grades. -/
def gradedPieceReindexIso (T : J ⥤ I) {i j : J} (u : i ⟶ j) :
    reindexFunctor (C := C) T ⋙ gradedPieceFunctor u ≅ gradedPieceFunctor (T.map u) :=
  NatIso.ofComponents (fun F => Iso.refl _) (by
    intro F G f
    change gradedPieceMap (T.map u) f ≫ 𝟙 _ = 𝟙 _ ≫ gradedPieceMap (T.map u) f
    simp only [Category.comp_id, Category.id_comp])

/-- The reindexing comparison keeps the actual original quotient projection. -/
@[reassoc]
theorem gradedPieceReindexIso_π (T : J ⥤ I) {i j : J} (u : i ⟶ j)
    (F : FilteredObject C I) :
    (gradedPieceProjection u).app ((reindexFunctor T).obj F) ≫
        (gradedPieceReindexIso T u).hom.app F =
      (gradedPieceProjection (T.map u)).app F := by
  change cokernel.π (F.filtration.diagram.map (T.map u)) ≫ 𝟙 _ =
    cokernel.π (F.filtration.diagram.map (T.map u))
  exact Category.comp_id _

end CategoryTheory.FilteredObject
