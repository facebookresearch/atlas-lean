/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Actual matching and remaining limits of a partially ordered source

Every source arrow is retained in the full original diagram. Matching
objects use precisely the actual strictly greater source objects, and
remaining objects delete exactly the specified original object. The
matching cone, original full projections and their remaining-source
comparison retain every actual coefficient map and naturality equation.
These are limit constructions and source readbacks, without a diagram model.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public section

noncomputable section
universe w v u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.PosetMatchingLimits

variable {J : Type w} [PartialOrder J] {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C]

/-- The exact matching source objects are the original strictly greater objects. -/
def matchingObjects (p : J) : ObjectProperty J := fun q => p < q

/-- The exact remaining source deletes the single supplied original object. -/
def remainingObjects (p : J) : ObjectProperty J := fun q => q ≠ p

/-- The original full matching source retains all original comparisons between its objects. -/
abbrev Matching (p : J) := (matchingObjects p).FullSubcategory

/-- The original full remaining source retains all original comparisons between its objects. -/
abbrev Remaining (p : J) := (remainingObjects p).FullSubcategory

/-- The complete actual matching source inclusion keeps the original objects and comparison maps. -/
def matchingInclusion (p : J) : Matching p ⥤ J := (matchingObjects p).ι

/-- The complete actual remaining source inclusion keeps the original objects and comparison maps. -/
def remainingInclusion (p : J) : Remaining p ⥤ J := (remainingObjects p).ι

/-- Every actual matching object is the same original remaining object. -/
def matchingToRemaining (p : J) : Matching p ⥤ Remaining p where
  obj q := ⟨q.obj, Ne.symm (ne_of_lt q.property)⟩
  map f := ObjectProperty.homMk f.hom
  map_id q := by apply ObjectProperty.hom_ext; rfl
  map_comp f h := by apply ObjectProperty.hom_ext; rfl

/-- The complete actual matching-to-remaining source comparison retains literally the same original source inclusion. -/
theorem matchingToRemaining_comp (p : J) : matchingToRemaining p ⋙ remainingInclusion p = matchingInclusion p := rfl

/-- The whole matching diagram has the same original coefficient values and maps. -/
abbrev matchingDiagram (X : J ⥤ C) (p : J) : Matching p ⥤ C := matchingInclusion p ⋙ X

/-- The whole remaining diagram has the same original coefficient values and maps. -/
abbrev remainingDiagram (X : J ⥤ C) (p : J) : Remaining p ⥤ C := remainingInclusion p ⋙ X

/-- The actual original value gives its complete matching cone through the actual original outgoing source maps. -/
def matchingCone (X : J ⥤ C) (p : J) : Cone (matchingDiagram X p) where
  pt := X.obj p
  π.app q := X.map (homOfLE (le_of_lt q.property))
  π.naturality q q' f := by
    change 𝟙 (X.obj p) ≫ X.map (homOfLE (le_of_lt q'.property)) =
      X.map (homOfLE (le_of_lt q.property)) ≫ X.map f.hom
    rw [Category.id_comp, ← X.map_comp]
    congr 1

/-- The actual original matching map is the universal map of the complete original matching cone. -/
def matchingMap (X : J ⥤ C) (p : J) : X.obj p ⟶ limit (matchingDiagram X p) :=
  limit.lift (matchingDiagram X p) (matchingCone X p)

/-- Each full original matching projection is exactly its unchanged original coefficient arrow. -/
theorem matchingMap_π (X : J ⥤ C) (p : J) (q : Matching p) :
    matchingMap X p ≫ limit.π (matchingDiagram X p) q = X.map (homOfLE (le_of_lt q.property)) :=
  limit.lift_π (matchingCone X p) q

/-- The complete original full source limit retains its original remaining-source projection. -/
def remainingProjection (X : J ⥤ C) (p : J) : limit X ⟶ limit (remainingDiagram X p) :=
  limit.pre X (remainingInclusion p)

/-- Every original remaining-source projection keeps the same full original source coefficient. -/
theorem remainingProjection_π (X : J ⥤ C) (p : J) (q : Remaining p) :
    remainingProjection X p ≫ limit.π (remainingDiagram X p) q = limit.π X q.obj :=
  limit.pre_π X (remainingInclusion p) q

/-- The complete remaining-source limit retains all actual matching coefficients through the same original
  source inclusion. -/
def remainingMatchingMap (X : J ⥤ C) (p : J) :
    limit (remainingDiagram X p) ⟶ limit (matchingDiagram X p) :=
  limit.pre (remainingDiagram X p) (matchingToRemaining p)

/-- Every actual remaining-to-matching projection is the same complete original remaining coefficient. -/
theorem remainingMatchingMap_π (X : J ⥤ C) (p : J) (q : Matching p) :
    remainingMatchingMap X p ≫ limit.π (matchingDiagram X p) q =
      limit.π (remainingDiagram X p) ((matchingToRemaining p).obj q) :=
  limit.pre_π (remainingDiagram X p) (matchingToRemaining p) q

/-- The original full source limit and its original selected coefficient commute on the entire original matching
  source. -/
theorem full_matching_condition (X : J ⥤ C) (p : J) :
    limit.π X p ≫ matchingMap X p = remainingProjection X p ≫ remainingMatchingMap X p := by
  apply limit.hom_ext
  intro q
  let r : Remaining p := ⟨q.obj, Ne.symm (ne_of_lt q.property)⟩
  have hR : remainingMatchingMap X p ≫ limit.π (matchingDiagram X p) q =
      limit.π (remainingDiagram X p) r := remainingMatchingMap_π X p q
  have hF : remainingProjection X p ≫ limit.π (remainingDiagram X p) r = limit.π X q.obj :=
    remainingProjection_π X p r
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun h => limit.π X p ≫ h) (matchingMap_π X p q)).trans
      ((limit.w X (homOfLE (le_of_lt q.property))).trans
        (hF.symm.trans ((congrArg (fun h => remainingProjection X p ≫ h) hR.symm).trans
          (Category.assoc _ _ _).symm))))

/-- The full original matching transformation is the same original coefficient transformation restricted to the
  complete actual matching source. -/
abbrev matchingTransformation {X Y : J ⥤ C} (f : X ⟶ Y) (p : J) : matchingDiagram X p ⟶ matchingDiagram Y p :=
  Functor.whiskerLeft (matchingInclusion p) f

/-- Every original coefficient transformation commutes with its entire original matching cone and both matching
  limit maps. -/
theorem matchingMap_naturality {X Y : J ⥤ C} (f : X ⟶ Y) (p : J) :
    matchingMap X p ≫ limMap (matchingTransformation f p) = f.app p ≫ matchingMap Y p := by
  apply limit.hom_ext
  intro q
  calc
    _ = (matchingMap X p ≫ limit.π (matchingDiagram X p) q) ≫ f.app q.obj := by
      rw [Category.assoc, limMap_π, ← Category.assoc]
      rfl
    _ = X.map (homOfLE (le_of_lt q.property)) ≫ f.app q.obj :=
      congrArg (fun h => h ≫ f.app q.obj) (matchingMap_π X p q)
    _ = f.app p ≫ Y.map (homOfLE (le_of_lt q.property)) := f.naturality _
    _ = _ := (congrArg (fun h => f.app p ≫ h) (matchingMap_π Y p q).symm).trans (Category.assoc _ _ _).symm

/-- The entire actual relative matching map keeps the original coefficient and its complete original matching
  cone under the same original pullback. -/
def relativeMatchingMap {X Y : J ⥤ C} (f : X ⟶ Y) (p : J) :
    X.obj p ⟶ pullback (limMap (matchingTransformation f p)) (matchingMap Y p) :=
  pullback.lift (matchingMap X p) (f.app p) (matchingMap_naturality f p)

end CategoryTheory.Limits.PosetMatchingLimits
