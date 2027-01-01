/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Filtration.GradedPieceFunctor

/-!
# Cutoffs of original native graded pieces

For composable index arrows `v : k ⟶ i` and `u : i ⟶ j`, the actual
filtration map at `v` induces a quotient from the grade at `v ≫ u` to the
grade at `u`. Its target-level component is the identity, so it retains
the original quotient projection. Arbitrary filtered coefficients commute
with these cutoffs through their native graded-piece maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits

universe uC vC uI vI

namespace CategoryTheory.FilteredObject

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasCokernels C]
    {I : Type uI} [Category.{vI} I] {i j k : I} (u : i ⟶ j) (v : k ⟶ i)

/-- The original composable index maps induce the native quotient cutoff. -/
def gradedPieceCutoff (F : FilteredObject C I) : gradedPiece (v ≫ u) F ⟶ gradedPiece u F :=
  cokernel.map (F.filtration.diagram.map (v ≫ u)) (F.filtration.diagram.map u)
    (F.filtration.diagram.map v) (𝟙 _) (by rw [Category.comp_id, Functor.map_comp])

/-- A cutoff retains the original projection at its unchanged target level. -/
@[reassoc]
theorem gradedPieceCutoff_π (F : FilteredObject C I) :
    cokernel.π (F.filtration.diagram.map (v ≫ u)) ≫ gradedPieceCutoff u v F =
      cokernel.π (F.filtration.diagram.map u) := by
  dsimp only [gradedPieceCutoff, cokernel.map]
  rw [cokernel.π_desc, Category.id_comp]

/-- The native graded coefficient and original cutoff commute. -/
@[reassoc]
theorem gradedPieceCutoff_coefficient {F G : FilteredObject C I} (f : F ⟶ G) :
    gradedPieceMap (v ≫ u) f ≫ gradedPieceCutoff u v G =
      gradedPieceCutoff u v F ≫ gradedPieceMap u f := by
  apply (cancel_epi (cokernel.π (F.filtration.diagram.map (v ≫ u)))).1
  calc
    cokernel.π (F.filtration.diagram.map (v ≫ u)) ≫
        (gradedPieceMap (v ≫ u) f ≫ gradedPieceCutoff u v G) =
        f.natTrans.app j ≫ cokernel.π (G.filtration.diagram.map (v ≫ u)) ≫
          gradedPieceCutoff u v G :=
      gradedPieceMap_π_assoc (v ≫ u) f (gradedPieceCutoff u v G)
    _ = f.natTrans.app j ≫ cokernel.π (G.filtration.diagram.map u) :=
      congrArg (fun g : G.filtration.obj j ⟶ gradedPiece u G => f.natTrans.app j ≫ g)
        (gradedPieceCutoff_π u v G)
    _ = cokernel.π (F.filtration.diagram.map u) ≫ gradedPieceMap u f :=
      (gradedPieceMap_π u f).symm
    _ = cokernel.π (F.filtration.diagram.map (v ≫ u)) ≫
        (gradedPieceCutoff u v F ≫ gradedPieceMap u f) :=
      (gradedPieceCutoff_π_assoc u v F (gradedPieceMap u f)).symm

end CategoryTheory.FilteredObject
