/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Filtration.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Graded pieces of native filtered objects

For an arrow `i ⟶ j` in the filtration index category, the graded piece is
the cokernel of the original map from level `i` to level `j`. A morphism of
native filtered objects induces its actual cokernel map. The quotient
projection is natural, so the original level maps form a morphism of the
corresponding short exact sequences.

The short five lemma transports an isomorphism from a lower level and its
graded piece to the next level. No strictness or preservation of products
is required. The grade functor itself only requires zero morphisms and
cokernels in the target category.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits

universe uC vC uI vI

namespace CategoryTheory.FilteredObject

variable {C : Type uC} [Category.{vC} C] {I : Type uI} [Category.{vI} I]

/-- Evaluation of the original filtration diagram at one index. -/
def stepFunctor (i : I) : FilteredObject C I ⥤ C where
  obj F := F.filtration.obj i
  map f := f.natTrans.app i
  map_id F := rfl
  map_comp f g := rfl

/-- The original transition and its actual coefficient square define an arrow functor. -/
def transitionArrowFunctor {i j : I} (u : i ⟶ j) : FilteredObject C I ⥤ Arrow C where
  obj F := Arrow.mk (F.filtration.diagram.map u)
  map f := Arrow.homMk (f.natTrans.app i) (f.natTrans.app j)
    (f.natTrans.naturality u).symm
  map_id F := by ext <;> rfl
  map_comp f g := by ext <;> rfl

/-- Every original filtration transition is monic through its structure map. -/
instance filtrationMap_mono (F : FilteredObject C I) {i j : I} (u : i ⟶ j) :
    Mono (F.filtration.diagram.map u) :=
  mono_of_mono_fac (show F.filtration.diagram.map u ≫ F.filtration.ι.app j =
      F.filtration.ι.app i by
    have hn := F.filtration.ι.naturality u
    change F.filtration.diagram.map u ≫ F.filtration.ι.app j =
      F.filtration.ι.app i ≫ 𝟙 F.X at hn
    exact hn.trans (Category.comp_id _))

section Cokernels

variable [HasZeroMorphisms C] [HasCokernels C]
    {i j : I} (u : i ⟶ j)

/-- The graded object is the cokernel of the actual original transition. -/
abbrev gradedPiece (F : FilteredObject C I) : C :=
  cokernel (F.filtration.diagram.map u)

/-- Original graded pieces are obtained by composing with the native cokernel functor. -/
def gradedPieceFunctor : FilteredObject C I ⥤ C :=
  transitionArrowFunctor u ⋙ coker (C := C)

/-- An arbitrary filtered coefficient acts through the original naturality square. -/
abbrev gradedPieceMap {F G : FilteredObject C I} (f : F ⟶ G) :
    gradedPiece u F ⟶ gradedPiece u G :=
  (gradedPieceFunctor u).map f

/-- The native functor map is the cokernel map of the actual original coefficient square. -/
theorem gradedPieceMap_eq_cokernel_map {F G : FilteredObject C I} (f : F ⟶ G) :
    gradedPieceMap u f =
      cokernel.map (F.filtration.diagram.map u) (G.filtration.diagram.map u)
        (f.natTrans.app i) (f.natTrans.app j) (f.natTrans.naturality u) := rfl

/-- The induced grade map retains the original quotient projection. -/
@[reassoc]
theorem gradedPieceMap_π {F G : FilteredObject C I} (f : F ⟶ G) :
    cokernel.π (F.filtration.diagram.map u) ≫ gradedPieceMap u f =
      f.natTrans.app j ≫ cokernel.π (G.filtration.diagram.map u) :=
  ((coker.π C).naturality ((transitionArrowFunctor u).map f)).symm

/-- The identity coefficient induces the identity on the same original grade. -/
theorem gradedPieceMap_id (F : FilteredObject C I) :
    gradedPieceMap u (𝟙 F) = 𝟙 (gradedPiece u F) :=
  (gradedPieceFunctor u).map_id F

/-- Composition of coefficients is computed before the quotient projection. -/
theorem gradedPieceMap_comp {F G H : FilteredObject C I} (f : F ⟶ G) (g : G ⟶ H) :
    gradedPieceMap u (f ≫ g) = gradedPieceMap u f ≫ gradedPieceMap u g :=
  (gradedPieceFunctor u).map_comp f g

/-- The original level-to-grade projection is a natural transformation. -/
def gradedPieceProjection : stepFunctor (C := C) j ⟶ gradedPieceFunctor u :=
  Functor.whiskerLeft (transitionArrowFunctor u) (coker.π C)

end Cokernels

section Abelian

variable [Abelian C] {i j : I} (u : i ⟶ j)

/-- The original monic transition and its cokernel form the native short exact sequence. -/
abbrev gradedPieceSequence (F : FilteredObject C I) : ShortComplex C :=
  ShortComplex.cokernelSequence (F.filtration.diagram.map u)

/-- Short exactness follows from the actual filtration mono and native cokernel. -/
theorem gradedPieceSequence_shortExact (F : FilteredObject C I) :
    (gradedPieceSequence u F).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by
    change Mono (F.filtration.diagram.map u)
    exact filtrationMap_mono F u
  epi_g := inferInstance

/-- A filtered coefficient induces the same original three-component sequence map. -/
def gradedPieceSequenceMap {F G : FilteredObject C I} (f : F ⟶ G) :
    gradedPieceSequence u F ⟶ gradedPieceSequence u G where
  τ₁ := f.natTrans.app i
  τ₂ := f.natTrans.app j
  τ₃ := gradedPieceMap u f
  comm₁₂ := (f.natTrans.naturality u).symm
  comm₂₃ := (gradedPieceMap_π u f).symm

/-- Lower-level and grade isomorphisms earn the next original level isomorphism. -/
theorem isIso_step_of_isIso_source_and_grade {F G : FilteredObject C I} (f : F ⟶ G)
    [IsIso (f.natTrans.app i)] [IsIso ((gradedPieceFunctor u).map f)] :
    IsIso (f.natTrans.app j) := by
  let φ := gradedPieceSequenceMap u f
  haveI : IsIso φ.τ₁ := by
    change IsIso (f.natTrans.app i)
    infer_instance
  haveI : IsIso φ.τ₃ := by
    change IsIso ((gradedPieceFunctor u).map f)
    infer_instance
  change IsIso φ.τ₂
  exact ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ
    (gradedPieceSequence_shortExact u F) (gradedPieceSequence_shortExact u G)

end Abelian

end CategoryTheory.FilteredObject
