/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.PosetMatchingLimits
public import Mathlib.Order.UpperLower.Basic

/-!
# Actual upper-closed subsource limits and one-object deletion

The original source is fixed throughout finite induction. Each full
upper-closed subsource retains every original matching object above its
selected point. Deleting a minimal object preserves upper closure.
The whole selected coefficient and remaining-source limit retain the
same original matching cone and all original source projections.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public section

noncomputable section
universe w v u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.PosetUpperClosedLimits

open PosetMatchingLimits
variable {J : Type w} [PartialOrder J] {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C]

/-- The original subsource after deletion retains precisely the same objects except the single selected original
  object. -/
def deletionObjects (s : ObjectProperty J) (p : J) : ObjectProperty J := fun q => s q ∧ q ≠ p

/-- Every whole original post-deletion object and arrow remains its same original subsource object and arrow. -/
def deletionToSubset (s : ObjectProperty J) (p : J) :
    (deletionObjects s p).FullSubcategory ⥤ s.FullSubcategory where
  obj q := ⟨q.obj, q.property.1⟩
  map f := ObjectProperty.homMk f.hom
  map_id q := by apply ObjectProperty.hom_ext; rfl
  map_comp f h := by apply ObjectProperty.hom_ext; rfl

/-- All original matching objects above a selected point remain the same original objects after its deletion. -/
def matchingToDeletion (s : ObjectProperty J) (p : J) (hp : s p) (hs : IsUpperSet (Set.ofPred s)) :
    Matching p ⥤ (deletionObjects s p).FullSubcategory where
  obj q := ⟨q.obj, hs (le_of_lt q.property) hp, Ne.symm (ne_of_lt q.property)⟩
  map f := ObjectProperty.homMk f.hom
  map_id q := by apply ObjectProperty.hom_ext; rfl
  map_comp f h := by apply ObjectProperty.hom_ext; rfl

/-- The full original post-deletion source projection is literally the same original source inclusion. -/
theorem deletionToSubset_comp (s : ObjectProperty J) (p : J) :
    deletionToSubset s p ⋙ s.ι = (deletionObjects s p).ι := rfl

/-- The full original matching-source inclusion through post-deletion objects is literally its same original
  source inclusion. -/
theorem matchingToDeletion_comp (s : ObjectProperty J) (p : J) (hp : s p) (hs : IsUpperSet (Set.ofPred s)) :
    matchingToDeletion s p hp hs ⋙ (deletionObjects s p).ι = matchingInclusion p := rfl

/-- The original full subsource diagram retains every original coefficient and source arrow. -/
abbrev subsetDiagram (X : J ⥤ C) (s : ObjectProperty J) : s.FullSubcategory ⥤ C := s.ι ⋙ X

/-- The original full diagram after deletion retains every original remaining coefficient and source arrow. -/
abbrev deletionDiagram (X : J ⥤ C) (s : ObjectProperty J) (p : J) :
    (deletionObjects s p).FullSubcategory ⥤ C := (deletionObjects s p).ι ⋙ X

/-- The complete original subsource limit keeps the same whole original projection to its post-deletion source. -/
def deletionProjection (X : J ⥤ C) (s : ObjectProperty J) (p : J) :
    limit (subsetDiagram X s) ⟶ limit (deletionDiagram X s p) :=
  limit.pre (subsetDiagram X s) (deletionToSubset s p)

/-- The post-deletion source retains every same original matching coefficient above its selected point. -/
def deletionMatchingMap (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p) (hs : IsUpperSet (Set.ofPred s)) :
    limit (deletionDiagram X s p) ⟶ limit (matchingDiagram X p) :=
  limit.pre (deletionDiagram X s p) (matchingToDeletion s p hp hs)

/-- Every original post-deletion projection keeps the identical original coefficient in the whole original subsource. -/
theorem deletionProjection_π (X : J ⥤ C) (s : ObjectProperty J) (p : J)
    (q : (deletionObjects s p).FullSubcategory) :
    deletionProjection X s p ≫ limit.π (deletionDiagram X s p) q =
      limit.π (subsetDiagram X s) ⟨q.obj, q.property.1⟩ :=
  limit.pre_π (subsetDiagram X s) (deletionToSubset s p) q

/-- Every full original post-deletion matching projection is the same unchanged original source coefficient. -/
theorem deletionMatchingMap_π (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p)
    (hs : IsUpperSet (Set.ofPred s)) (q : Matching p) :
    deletionMatchingMap X s p hp hs ≫ limit.π (matchingDiagram X p) q =
      limit.π (deletionDiagram X s p) ((matchingToDeletion s p hp hs).obj q) :=
  limit.pre_π (deletionDiagram X s p) (matchingToDeletion s p hp hs) q

/-- The entire original selected coefficient and post-deletion limit retain exactly the same original matching
  condition. -/
theorem subset_matching_condition (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p)
    (hs : IsUpperSet (Set.ofPred s)) :
    limit.π (subsetDiagram X s) ⟨p, hp⟩ ≫ matchingMap X p =
      deletionProjection X s p ≫ deletionMatchingMap X s p hp hs := by
  apply limit.hom_ext
  intro q
  let r : (deletionObjects s p).FullSubcategory :=
    ⟨q.obj, hs (le_of_lt q.property) hp, Ne.symm (ne_of_lt q.property)⟩
  let t : s.FullSubcategory := ⟨q.obj, hs (le_of_lt q.property) hp⟩
  have hR : deletionMatchingMap X s p hp hs ≫ limit.π (matchingDiagram X p) q =
      limit.π (deletionDiagram X s p) r := deletionMatchingMap_π X s p hp hs q
  have hF : deletionProjection X s p ≫ limit.π (deletionDiagram X s p) r =
      limit.π (subsetDiagram X s) t := deletionProjection_π X s p r
  let f : (⟨p, hp⟩ : s.FullSubcategory) ⟶ t := ObjectProperty.homMk (homOfLE (le_of_lt q.property))
  have hN : limit.π (subsetDiagram X s) ⟨p, hp⟩ ≫ X.map (homOfLE (le_of_lt q.property)) =
      limit.π (subsetDiagram X s) t := limit.w (subsetDiagram X s) f
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun h => limit.π (subsetDiagram X s) ⟨p, hp⟩ ≫ h) (matchingMap_π X p q)).trans
      (hN.trans (hF.symm.trans
        ((congrArg (fun h => deletionProjection X s p ≫ h) hR.symm).trans (Category.assoc _ _ _).symm))))

end CategoryTheory.Limits.PosetUpperClosedLimits
