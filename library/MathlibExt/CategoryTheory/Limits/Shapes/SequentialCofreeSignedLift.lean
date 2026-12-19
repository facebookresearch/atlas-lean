/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialDerivedLimOne
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofreeResolution

/-!
# Original product tuples and signed cofree backward lifts

The finite backward section of the actual cofree difference has last coordinate zero. Applying
it to the compatible second-term tuple obtained from minus an original product tuple a gives
first-term lifts whose truncation difference is the original stage unit applied to a_n. Their
cochain differential is the compatible second-term tuple minus a. These are actual categorical
lift equations before taking any homology class or quotient.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits.SequentialCofree

variable (C : Type u) [Category.{v} C] [Abelian C] [HasCountableProducts C]

/-- The original tuple is inserted into the actual second cofree limit with a minus sign, then
projected to stage n. -/
def signedSecondCoordinate (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) (n : ℕ) :
    A ⟶ ((sequentialCofreeSecondFunctor C).obj X).obj (op n) :=
  (-a) ≫ (sequentialCofreeSecondLimitProductIso C X).inv ≫
    limit.π ((sequentialCofreeSecondFunctor C).obj X) (op n)

/-- The actual finite backward section lifts each signed second-term coordinate. -/
def signedBackwardLift (X : ℕᵒᵖ ⥤ C) {A : C} (a : A ⟶ sequentialProduct X) (n : ℕ) :
    A ⟶ ((sequentialCofreeFunctor C).obj X).obj (op n) :=
  signedSecondCoordinate C X a n ≫ sequentialCofreeDifferenceStageSection C X n

/-- The backward section has zero original last-coordinate retraction. -/
@[reassoc]
theorem backwardSection_last_zero (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    sequentialCofreeDifferenceStageSection C X n ≫
      sequentialCofreeStageRetraction C X n = 0 := by
  simp only [sequentialCofreeDifferenceStageSection, sequentialCofreeStageRetraction,
    Category.assoc, Iso.inv_hom_id_assoc, sequentialCofreeDifferenceMatrixSection_π,
    sequentialCofreeBackwardCoordinate_last, comp_zero]

/-- The preceding last coordinate of the next-stage backward section is the last second-term
coordinate. The next-stage last coordinate itself is zero. -/
@[reassoc]
theorem backwardSection_step_last (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    sequentialCofreeDifferenceStageSection C X (n + 1) ≫
        ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op ≫
          sequentialCofreeStageRetraction C X n =
      (sequentialCofreePrefixIso C (sequentialCofreeShift C X) (n + 1)).hom ≫
        Pi.π _ (Fin.last (n + 1)) := by
  have hi : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext rfl
  simp only [sequentialCofreeStageRetraction, Category.assoc, sequentialCofreeTransition_π,
    sequentialCofreeDifferenceStageSection, Iso.inv_hom_id_assoc,
    sequentialCofreeDifferenceMatrixSection_π, sequentialCofreeBackwardCoordinate_castSucc,
    hi, sequentialCofreeBackwardCoordinate_last, zero_comp, add_zero]

/-- The inverse shifted-product chart inserts every original coefficient at the next index. -/
@[reassoc]
theorem shiftedProduct_inv_π_succ (X : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialCofreeShiftProductIso C X).inv ≫
        Pi.π (fun k : ℕ => (sequentialCofreeShift C X).obj (op k)) (n + 1) =
      Pi.π (fun k : ℕ => X.obj (op k)) n :=
  Pi.lift_comp_π _ _

/-- The last second-term coordinate at stage n+1 is minus the original tuple coordinate a_n. -/
@[reassoc]
theorem signedSecondCoordinate_last (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    signedSecondCoordinate C X a (n + 1) ≫
        (sequentialCofreePrefixIso C (sequentialCofreeShift C X) (n + 1)).hom ≫
          Pi.π _ (Fin.last (n + 1)) =
      -(a ≫ Pi.π (fun k : ℕ => X.obj (op k)) n) := by
  simp only [signedSecondCoordinate, Category.assoc,
    sequentialCofreeLimitProductIso_finite_π, sequentialCofreeSecondLimitProductIso,
    Iso.trans_inv, Iso.inv_hom_id_assoc, shiftedProduct_inv_π_succ, Fin.val_last,
    Preadditive.neg_comp]

/-- The signed second-term coordinates are genuinely compatible with the original truncations.
-/
@[reassoc]
theorem signedSecondCoordinate_step (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    signedSecondCoordinate C X a (n + 1) ≫
        ((sequentialCofreeSecondFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op =
      signedSecondCoordinate C X a n := by
  simp only [signedSecondCoordinate, Category.assoc, limit.w]

/-- The actual cochain differential of the backward lift is the signed second-term coordinate.
-/
@[reassoc]
theorem signedBackwardLift_difference (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    signedBackwardLift C X a n ≫ sequentialCofreeDifferenceStage C X n =
      signedSecondCoordinate C X a n := by
  simpa only [signedBackwardLift, sequentialCofreeDifferenceStageSplitEpi,
    Category.assoc, Category.comp_id] using
    congrArg (fun f => signedSecondCoordinate C X a n ≫ f)
      (sequentialCofreeDifferenceStageSplitEpi C X n).id

/-- The current-stage last coordinate of the backward lift is zero. -/
@[reassoc]
theorem signedBackwardLift_last_zero (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    signedBackwardLift C X a n ≫ sequentialCofreeStageRetraction C X n = 0 := by
  simp only [signedBackwardLift, Category.assoc, backwardSection_last_zero, comp_zero]

/-- Truncating the next-stage lift gives minus a_n in the original current-stage last coordinate.
-/
@[reassoc]
theorem signedBackwardLift_step_last (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    signedBackwardLift C X a (n + 1) ≫
        ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op ≫
          sequentialCofreeStageRetraction C X n =
      -(a ≫ Pi.π (fun k : ℕ => X.obj (op k)) n) := by
  simp only [signedBackwardLift, Category.assoc, backwardSection_step_last,
    signedSecondCoordinate_last]

/-- The truncation difference of the actual backward lifts lies in the actual cofree kernel. -/
theorem signedBackwardLift_step_difference_zero (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    (signedBackwardLift C X a n - signedBackwardLift C X a (n + 1) ≫
      ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op) ≫
        sequentialCofreeDifferenceStage C X n = 0 := by
  simp only [Preadditive.sub_comp, Category.assoc, sequentialCofreeDifferenceStage_transition,
    signedBackwardLift_difference, signedBackwardLift_difference_assoc,
    signedSecondCoordinate_step, sub_self]

/-- The truncation difference has precisely the original input coordinate a_n as last value. -/
theorem signedBackwardLift_step_retraction (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    (signedBackwardLift C X a n - signedBackwardLift C X a (n + 1) ≫
      ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op) ≫
        sequentialCofreeStageRetraction C X n = a ≫ Pi.π _ n := by
  rw [Preadditive.sub_comp, signedBackwardLift_last_zero, Category.assoc,
    signedBackwardLift_step_last]
  simp only [zero_sub, neg_neg]

/-- The actual cofree kernel factorization identifies the truncation difference with the original
stage unit applied to a_n. This is the lift equation for the native Milnor boundary. -/
theorem signedBackwardLift_step_unit (X : ℕᵒᵖ ⥤ C) {A : C}
    (a : A ⟶ sequentialProduct X) (n : ℕ) :
    signedBackwardLift C X a n - signedBackwardLift C X a (n + 1) ≫
        ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op =
      a ≫ Pi.π _ n ≫ ((sequentialCofreeUnit C).app X).app (op n) := by
  have h := sequentialCofreeDifferenceStage_kernel_factor C X n
    (signedBackwardLift C X a n - signedBackwardLift C X a (n + 1) ≫
      ((sequentialCofreeFunctor C).obj X).map (homOfLE (Nat.le_succ n)).op)
    (signedBackwardLift_step_difference_zero C X a n)
  simpa only [signedBackwardLift_step_retraction, Category.assoc] using h.symm

end CategoryTheory.Limits.SequentialCofree
