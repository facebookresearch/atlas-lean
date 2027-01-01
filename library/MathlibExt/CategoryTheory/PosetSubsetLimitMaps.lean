/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.PosetMinimalLimitGlue
public import MathlibExt.CategoryTheory.RelativePullbackComparison

/-!
# Actual original maps in the one-object inverse-limit step

All original subset, remaining and matching transformations retain their
complete coefficient projections. The constructed original source
pullbacks give the full original limit map its genuine relative class
law from the original matching relative map and remaining-source map.
No full limit-map class law is assumed.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public section

noncomputable section
universe w v u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.PosetSubsetLimitMaps

open PosetMatchingLimits PosetUpperClosedLimits PosetMinimalLimitGlue
variable {J : Type w} [PartialOrder J] {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C]

/-- The whole original subset map is the limit of the same original coefficient transformation on the original
  full subsource. -/
def subsetLimitMap {X Y : J ⥤ C} (f : X ⟶ Y) (s : ObjectProperty J) :
    limit (subsetDiagram X s) ⟶ limit (subsetDiagram Y s) := limMap (Functor.whiskerLeft s.ι f)

/-- The whole original post-deletion map is the limit of the same original coefficient transformation on the
  unchanged remaining source. -/
def deletionLimitMap {X Y : J ⥤ C} (f : X ⟶ Y) (s : ObjectProperty J) (p : J) :
    limit (deletionDiagram X s p) ⟶ limit (deletionDiagram Y s p) :=
  limMap (Functor.whiskerLeft (deletionObjects s p).ι f)

/-- Every whole original subset map retains its actual original coefficient transformation on each original
  source projection. -/
theorem subsetLimitMap_π {X Y : J ⥤ C} (f : X ⟶ Y) (s : ObjectProperty J) (q : s.FullSubcategory) :
    subsetLimitMap f s ≫ limit.π (subsetDiagram Y s) q =
      limit.π (subsetDiagram X s) q ≫ f.app q.obj := limMap_π (Functor.whiskerLeft s.ι f) q

/-- Every whole original post-deletion map retains the same original coefficient transformation on each
  remaining source projection. -/
theorem deletionLimitMap_π {X Y : J ⥤ C} (f : X ⟶ Y) (s : ObjectProperty J) (p : J)
    (q : (deletionObjects s p).FullSubcategory) :
    deletionLimitMap f s p ≫ limit.π (deletionDiagram Y s p) q =
      limit.π (deletionDiagram X s p) q ≫ f.app q.obj :=
  limMap_π (Functor.whiskerLeft (deletionObjects s p).ι f) q

/-- The whole original subset transformation retains its selected original coefficient exactly. -/
theorem selected_naturality {X Y : J ⥤ C} (f : X ⟶ Y) (s : ObjectProperty J) (p : J) (hp : s p) :
    limit.π (subsetDiagram X s) ⟨p, hp⟩ ≫ f.app p = subsetLimitMap f s ≫ limit.π (subsetDiagram Y s) ⟨p, hp⟩ :=
  (subsetLimitMap_π f s ⟨p, hp⟩).symm

/-- The entire original subset map and original remaining-source projection commute on every unchanged original
  source coefficient. -/
theorem deletionProjection_naturality {X Y : J ⥤ C} (f : X ⟶ Y) (s : ObjectProperty J) (p : J) :
    deletionProjection X s p ≫ deletionLimitMap f s p = subsetLimitMap f s ≫ deletionProjection Y s p := by
  apply limit.hom_ext
  intro q
  let t : s.FullSubcategory := ⟨q.obj, q.property.1⟩
  have hx : deletionProjection X s p ≫ limit.π (deletionDiagram X s p) q = limit.π (subsetDiagram X s) t :=
    deletionProjection_π X s p q
  have hy : deletionProjection Y s p ≫ limit.π (deletionDiagram Y s p) q = limit.π (subsetDiagram Y s) t :=
    deletionProjection_π Y s p q
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => deletionProjection X s p ≫ k) (deletionLimitMap_π f s p q)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun k => k ≫ f.app q.obj) hx).trans
          ((subsetLimitMap_π f s t).symm.trans
            ((congrArg (fun k => subsetLimitMap f s ≫ k) hy.symm).trans (Category.assoc _ _ _).symm)))))

/-- The entire remaining-source map and original matching projection commute with the complete original matching
  transformation. -/
theorem deletionMatchingMap_naturality {X Y : J ⥤ C} (f : X ⟶ Y) (s : ObjectProperty J) (p : J)
    (hp : s p) (hs : IsUpperSet (Set.ofPred s)) :
    deletionMatchingMap X s p hp hs ≫ limMap (matchingTransformation f p) =
      deletionLimitMap f s p ≫ deletionMatchingMap Y s p hp hs := by
  apply limit.hom_ext
  intro q
  let r := (matchingToDeletion s p hp hs).obj q
  have hx : deletionMatchingMap X s p hp hs ≫ limit.π (matchingDiagram X p) q = limit.π (deletionDiagram X s p) r :=
    deletionMatchingMap_π X s p hp hs q
  have hy : deletionMatchingMap Y s p hp hs ≫ limit.π (matchingDiagram Y p) q = limit.π (deletionDiagram Y s p) r :=
    deletionMatchingMap_π Y s p hp hs q
  have hm : limMap (matchingTransformation f p) ≫ limit.π (matchingDiagram Y p) q =
      limit.π (matchingDiagram X p) q ≫ f.app q.obj := limMap_π (matchingTransformation f p) q
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => deletionMatchingMap X s p hp hs ≫ k) hm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (fun k => k ≫ f.app q.obj) hx).trans
          ((deletionLimitMap_π f s p r).symm.trans
            ((congrArg (fun k => deletionLimitMap f s p ≫ k) hy.symm).trans (Category.assoc _ _ _).symm)))))

/-- The full original subset map has the genuinely proved class law from its actual relative matching
  coefficient map and unchanged original remaining-source map. -/
theorem subsetLimitMap_mem (W : MorphismProperty C) [W.IsStableUnderBaseChange] [W.IsStableUnderComposition]
    {X Y : J ⥤ C} (f : X ⟶ Y) (s : ObjectProperty J) (p : J) (hp : s p)
    (hs : IsUpperSet (Set.ofPred s)) (hmin : ∀ q, s q → q ≤ p → q = p)
    (hm : W (relativeMatchingMap f p)) (hr : W (deletionLimitMap f s p)) : W (subsetLimitMap f s) :=
  RelativePullbackComparison.map_mem W
    (limit.π (subsetDiagram X s) ⟨p, hp⟩) (deletionProjection X s p) (matchingMap X p) (deletionMatchingMap X s p hp hs)
    (limit.π (subsetDiagram Y s) ⟨p, hp⟩) (deletionProjection Y s p) (matchingMap Y p) (deletionMatchingMap Y s p hp hs)
    (limMap (matchingTransformation f p)) (deletionLimitMap f s p) (f.app p) (subsetLimitMap f s)
    (subsetLimit_isPullback X s p hp hs hmin) (subsetLimit_isPullback Y s p hp hs hmin)
    (matchingMap_naturality f p) (deletionMatchingMap_naturality f s p hp hs)
    (selected_naturality f s p hp) (deletionProjection_naturality f s p) hm hr

end CategoryTheory.Limits.PosetSubsetLimitMaps
