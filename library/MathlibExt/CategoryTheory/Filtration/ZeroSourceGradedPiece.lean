/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Filtration.GradedPieceCutoff

/-!
# Canonical native grades at actual zero source levels

When the original source level of an index arrow is zero, its original
quotient projection identifies the native grade with the target level.
These identifications preserve coefficients and quotient cutoffs. An
invertible target structure map then gives the original underlying-object
edge; its naturality requires no invertibility of the coefficient.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory.Limits

universe uC vC uI vI

namespace CategoryTheory.FilteredObject

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C] [HasCokernels C]
    {I : Type uI} [Category.{vI} I] {i j : I} (u : i ⟶ j)

/-- An actual zero source level makes the original grade projection invertible. -/
def zeroSourceGradedPieceIso (F : FilteredObject C I) (hF : IsZero (F.filtration.obj i)) :
    gradedPiece u F ≅ F.filtration.obj j := by
  letI : IsIso (cokernel.π (F.filtration.diagram.map u)) :=
    cokernel.π_of_zero (hF.eq_zero_of_src _)
  exact (asIso (cokernel.π (F.filtration.diagram.map u))).symm

/-- The canonical comparison keeps the original quotient projection. -/
@[reassoc]
theorem zeroSourceGradedPieceIso_π (F : FilteredObject C I)
    (hF : IsZero (F.filtration.obj i)) :
    cokernel.π (F.filtration.diagram.map u) ≫ (zeroSourceGradedPieceIso u F hF).hom =
      𝟙 (F.filtration.obj j) := by
  letI : IsIso (cokernel.π (F.filtration.diagram.map u)) :=
    cokernel.π_of_zero (hF.eq_zero_of_src _)
  change cokernel.π _ ≫ inv (cokernel.π _) = 𝟙 _
  exact IsIso.hom_inv_id _

/-- Arbitrary native coefficients commute with the canonical zero-source comparison. -/
@[reassoc]
theorem zeroSourceGradedPieceIso_coefficient {F G : FilteredObject C I} (f : F ⟶ G)
    (hF : IsZero (F.filtration.obj i)) (hG : IsZero (G.filtration.obj i)) :
    gradedPieceMap u f ≫ (zeroSourceGradedPieceIso u G hG).hom =
      (zeroSourceGradedPieceIso u F hF).hom ≫ f.natTrans.app j := by
  apply (cancel_epi (cokernel.π (F.filtration.diagram.map u))).1
  calc
    cokernel.π (F.filtration.diagram.map u) ≫
        (gradedPieceMap u f ≫ (zeroSourceGradedPieceIso u G hG).hom) =
        f.natTrans.app j ≫ cokernel.π (G.filtration.diagram.map u) ≫
          (zeroSourceGradedPieceIso u G hG).hom :=
      gradedPieceMap_π_assoc u f (zeroSourceGradedPieceIso u G hG).hom
    _ = f.natTrans.app j ≫ 𝟙 (G.filtration.obj j) :=
      congrArg (fun g : G.filtration.obj j ⟶ G.filtration.obj j => f.natTrans.app j ≫ g)
        (zeroSourceGradedPieceIso_π u G hG)
    _ = f.natTrans.app j := Category.comp_id _
    _ = cokernel.π (F.filtration.diagram.map u) ≫
        ((zeroSourceGradedPieceIso u F hF).hom ≫ f.natTrans.app j) :=
      (zeroSourceGradedPieceIso_π_assoc u F hF (f.natTrans.app j)).symm

/-- A full target structure map gives the original underlying-object edge. -/
def zeroSourceUnderlyingGradeIso (F : FilteredObject C I) (hF : IsZero (F.filtration.obj i))
    [IsIso (F.filtration.ι.app j)] : gradedPiece u F ≅ F.X :=
  zeroSourceGradedPieceIso u F hF ≪≫ asIso (F.filtration.ι.app j)

/-- The underlying edge retains the original target-level inclusion. -/
@[reassoc]
theorem zeroSourceUnderlyingGradeIso_π (F : FilteredObject C I)
    (hF : IsZero (F.filtration.obj i)) [IsIso (F.filtration.ι.app j)] :
    cokernel.π (F.filtration.diagram.map u) ≫ (zeroSourceUnderlyingGradeIso u F hF).hom =
      F.filtration.ι.app j := by
  change cokernel.π _ ≫ (zeroSourceGradedPieceIso u F hF).hom ≫ F.filtration.ι.app j = _
  rw [← Category.assoc, zeroSourceGradedPieceIso_π, Category.id_comp]

/-- The genuine full-level edge preserves the original underlying coefficient. -/
theorem zeroSourceUnderlyingGradeIso_coefficient {F G : FilteredObject C I} (f : F ⟶ G)
    (hF : IsZero (F.filtration.obj i)) (hG : IsZero (G.filtration.obj i))
    [IsIso (F.filtration.ι.app j)] [IsIso (G.filtration.ι.app j)] :
    gradedPieceMap u f ≫ (zeroSourceUnderlyingGradeIso u G hG).hom =
      (zeroSourceUnderlyingGradeIso u F hF).hom ≫ f.hom := by
  apply (cancel_epi (cokernel.π (F.filtration.diagram.map u))).1
  calc
    cokernel.π (F.filtration.diagram.map u) ≫
        (gradedPieceMap u f ≫ (zeroSourceUnderlyingGradeIso u G hG).hom) =
        f.natTrans.app j ≫ cokernel.π (G.filtration.diagram.map u) ≫
          (zeroSourceUnderlyingGradeIso u G hG).hom :=
      gradedPieceMap_π_assoc u f (zeroSourceUnderlyingGradeIso u G hG).hom
    _ = f.natTrans.app j ≫ G.filtration.ι.app j :=
      congrArg (fun g : G.filtration.obj j ⟶ G.X => f.natTrans.app j ≫ g)
        (zeroSourceUnderlyingGradeIso_π u G hG)
    _ = F.filtration.ι.app j ≫ f.hom := f.comm j
    _ = cokernel.π (F.filtration.diagram.map u) ≫
        ((zeroSourceUnderlyingGradeIso u F hF).hom ≫ f.hom) :=
      (zeroSourceUnderlyingGradeIso_π_assoc u F hF f.hom).symm

section Cutoff

variable {k : I} (v : k ⟶ i)

/-- When both original source levels vanish, every cutoff has the same canonical level reader. -/
theorem zeroSourceGradedPieceIso_cutoff (F : FilteredObject C I)
    (hi : IsZero (F.filtration.obj i)) (hk : IsZero (F.filtration.obj k)) :
    gradedPieceCutoff u v F ≫ (zeroSourceGradedPieceIso u F hi).hom =
      (zeroSourceGradedPieceIso (v ≫ u) F hk).hom := by
  apply (cancel_epi (cokernel.π (F.filtration.diagram.map (v ≫ u)))).1
  calc
    cokernel.π (F.filtration.diagram.map (v ≫ u)) ≫
        (gradedPieceCutoff u v F ≫ (zeroSourceGradedPieceIso u F hi).hom) =
        cokernel.π (F.filtration.diagram.map u) ≫ (zeroSourceGradedPieceIso u F hi).hom :=
      gradedPieceCutoff_π_assoc u v F (zeroSourceGradedPieceIso u F hi).hom
    _ = 𝟙 (F.filtration.obj j) := zeroSourceGradedPieceIso_π u F hi
    _ = cokernel.π (F.filtration.diagram.map (v ≫ u)) ≫
        (zeroSourceGradedPieceIso (v ≫ u) F hk).hom :=
      (zeroSourceGradedPieceIso_π (v ≫ u) F hk).symm

end Cutoff

end CategoryTheory.FilteredObject
