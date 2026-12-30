/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.CategoryTheory.PosetUpperClosedLimits

/-!
# Actual full source cones after deleting a minimal original object

The selected original coefficient and complete remaining source cone
construct every leg of the original full cone. Their actual matching
condition supplies all outgoing source maps; minimality excludes an
incoming map from another original source object. All other comparisons
are the original remaining-source limit comparisons. The full cone and
both original limit projections are constructed explicitly.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
@[expose] public section

noncomputable section
universe w v u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.PosetMinimalLimitGlue

open PosetMatchingLimits PosetUpperClosedLimits
variable {J : Type w} [PartialOrder J] {C : Type u} [Category.{v} C] [HasLimitsOfSize.{w, w} C]

/-- The actual full cone leg is the original selected coefficient or the unchanged original remaining-source
  coefficient. -/
def gluedLeg (X : J ⥤ C) (s : ObjectProperty J) (p : J) {T : C}
    (r : T ⟶ limit (deletionDiagram X s p)) (x : T ⟶ X.obj p) (q : s.FullSubcategory) : T ⟶ X.obj q.obj := by
  classical
  exact if h : q.obj = p then x ≫ eqToHom (congrArg X.obj h.symm)
    else r ≫ limit.π (deletionDiagram X s p) ⟨q.obj, q.property, h⟩

/-- The actual selected full source leg is literally its original supplied coefficient. -/
theorem gluedLeg_selected (X : J ⥤ C) (s : ObjectProperty J) (p : J) {T : C}
    (r : T ⟶ limit (deletionDiagram X s p)) (x : T ⟶ X.obj p) (hp : s p) :
    gluedLeg X s p r x ⟨p, hp⟩ = x := by
  classical
  simp [gluedLeg]

/-- Every actual nonselected full source leg is the unchanged original remaining-source projection. -/
theorem gluedLeg_other (X : J ⥤ C) (s : ObjectProperty J) (p : J) {T : C}
    (r : T ⟶ limit (deletionDiagram X s p)) (x : T ⟶ X.obj p) (q : s.FullSubcategory)
    (hq : q.obj ≠ p) :
    gluedLeg X s p r x q = r ≫ limit.π (deletionDiagram X s p) ⟨q.obj, q.property, hq⟩ := by
  classical
  simp [gluedLeg, hq]

/-- The full original matching condition retains each exact original outgoing coefficient map. -/
theorem matching_condition_π (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p)
    (hs : IsUpperSet (Set.ofPred s)) {T : C} (r : T ⟶ limit (deletionDiagram X s p)) (x : T ⟶ X.obj p)
    (h : x ≫ matchingMap X p = r ≫ deletionMatchingMap X s p hp hs) (q : Matching p) :
    x ≫ X.map (homOfLE (le_of_lt q.property)) =
      r ≫ limit.π (deletionDiagram X s p) ((matchingToDeletion s p hp hs).obj q) :=
  (congrArg (fun f => x ≫ f) (matchingMap_π X p q)).symm.trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun f => f ≫ limit.π (matchingDiagram X p) q) h).trans
        ((Category.assoc _ _ _).trans
          (congrArg (fun f => r ≫ f) (deletionMatchingMap_π X s p hp hs q)))))

/-- Every full original comparison is retained by the actual glued source legs, including all selected outgoing
  maps and every remaining map. -/
theorem gluedLeg_naturality (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p)
    (hs : IsUpperSet (Set.ofPred s)) (hmin : ∀ q, s q → q ≤ p → q = p) {T : C}
    (r : T ⟶ limit (deletionDiagram X s p)) (x : T ⟶ X.obj p)
    (h : x ≫ matchingMap X p = r ≫ deletionMatchingMap X s p hp hs)
    (q q' : s.FullSubcategory) (f : q ⟶ q') :
    gluedLeg X s p r x q' = gluedLeg X s p r x q ≫ X.map f.hom := by
  classical
  by_cases hq : q.obj = p
  · have hqe : q = (⟨p, hp⟩ : s.FullSubcategory) := ObjectProperty.FullSubcategory.ext hq
    subst q
    by_cases hq' : q'.obj = p
    · have hqe' : q' = (⟨p, hp⟩ : s.FullSubcategory) := ObjectProperty.FullSubcategory.ext hq'
      subst q'
      have hf : f.hom = 𝟙 p := Subsingleton.elim _ _
      simp [gluedLeg_selected, hf]
    · have hlt : p < q'.obj := lt_of_le_of_ne (leOfHom f.hom) (Ne.symm hq')
      let z : Matching p := ⟨q'.obj, hlt⟩
      let d : (deletionObjects s p).FullSubcategory := ⟨q'.obj, q'.property, hq'⟩
      have hscalar : x ≫ X.map (homOfLE (le_of_lt z.property)) =
          r ≫ limit.π (deletionDiagram X s p) d := matching_condition_π X s p hp hs r x h z
      have hf : homOfLE (le_of_lt z.property) = f.hom := Subsingleton.elim _ _
      have hx : x ≫ X.map f.hom = r ≫ limit.π (deletionDiagram X s p) d :=
        (congrArg (fun k => x ≫ X.map k) hf).symm.trans hscalar
      exact (gluedLeg_other X s p r x q' hq').trans
        (hx.symm.trans (congrArg (fun k => k ≫ X.map f.hom) (gluedLeg_selected X s p r x hp)).symm)
  · by_cases hq' : q'.obj = p
    · exact False.elim (hq (hmin q.obj q.property (hq' ▸ leOfHom f.hom)))
    · let d : (deletionObjects s p).FullSubcategory := ⟨q.obj, q.property, hq⟩
      let d' : (deletionObjects s p).FullSubcategory := ⟨q'.obj, q'.property, hq'⟩
      let df : d ⟶ d' := ObjectProperty.homMk f.hom
      have hn : limit.π (deletionDiagram X s p) d ≫ X.map f.hom = limit.π (deletionDiagram X s p) d' :=
        limit.w (deletionDiagram X s p) df
      exact (gluedLeg_other X s p r x q' hq').trans
        ((congrArg (fun k => r ≫ k) hn.symm).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun k => k ≫ X.map f.hom) (gluedLeg_other X s p r x q hq)).symm))

/-- The complete original full source cone is constructed from the supplied selected coefficient and actual
  remaining-source cone with all original comparisons proved. -/
def gluedCone (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p) (hs : IsUpperSet (Set.ofPred s))
    (hmin : ∀ q, s q → q ≤ p → q = p) {T : C} (r : T ⟶ limit (deletionDiagram X s p))
    (x : T ⟶ X.obj p) (h : x ≫ matchingMap X p = r ≫ deletionMatchingMap X s p hp hs) :
    Cone (subsetDiagram X s) where
  pt := T
  π.app q := gluedLeg X s p r x q
  π.naturality q q' f := by
    change 𝟙 T ≫ gluedLeg X s p r x q' = gluedLeg X s p r x q ≫ X.map f.hom
    rw [Category.id_comp]
    exact gluedLeg_naturality X s p hp hs hmin r x h q q' f

/-- The complete actual original full limit map is the universal map of the constructed original full source cone. -/
def gluedMap (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p) (hs : IsUpperSet (Set.ofPred s))
    (hmin : ∀ q, s q → q ≤ p → q = p) {T : C} (r : T ⟶ limit (deletionDiagram X s p))
    (x : T ⟶ X.obj p) (h : x ≫ matchingMap X p = r ≫ deletionMatchingMap X s p hp hs) :
    T ⟶ limit (subsetDiagram X s) := limit.lift (subsetDiagram X s) (gluedCone X s p hp hs hmin r x h)

/-- Every full actual original limit coefficient is exactly its corresponding constructed original source leg. -/
theorem gluedMap_π (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p) (hs : IsUpperSet (Set.ofPred s))
    (hmin : ∀ q, s q → q ≤ p → q = p) {T : C} (r : T ⟶ limit (deletionDiagram X s p))
    (x : T ⟶ X.obj p) (h : x ≫ matchingMap X p = r ≫ deletionMatchingMap X s p hp hs) (q : s.FullSubcategory) :
    gluedMap X s p hp hs hmin r x h ≫ limit.π (subsetDiagram X s) q = gluedLeg X s p r x q :=
  limit.lift_π (gluedCone X s p hp hs hmin r x h) q

/-- The whole constructed original full limit map retains the same original supplied selected coefficient. -/
theorem gluedMap_selected (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p) (hs : IsUpperSet (Set.ofPred s))
    (hmin : ∀ q, s q → q ≤ p → q = p) {T : C} (r : T ⟶ limit (deletionDiagram X s p))
    (x : T ⟶ X.obj p) (h : x ≫ matchingMap X p = r ≫ deletionMatchingMap X s p hp hs) :
    gluedMap X s p hp hs hmin r x h ≫ limit.π (subsetDiagram X s) ⟨p, hp⟩ = x :=
  (gluedMap_π X s p hp hs hmin r x h ⟨p, hp⟩).trans (gluedLeg_selected X s p r x hp)

/-- The whole constructed original full limit map retains the entire original supplied remaining-source cone. -/
theorem gluedMap_deletion (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p) (hs : IsUpperSet (Set.ofPred s))
    (hmin : ∀ q, s q → q ≤ p → q = p) {T : C} (r : T ⟶ limit (deletionDiagram X s p))
    (x : T ⟶ X.obj p) (h : x ≫ matchingMap X p = r ≫ deletionMatchingMap X s p hp hs) :
    gluedMap X s p hp hs hmin r x h ≫ deletionProjection X s p = r := by
  apply limit.hom_ext
  intro q
  let t : s.FullSubcategory := ⟨q.obj, q.property.1⟩
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => gluedMap X s p hp hs hmin r x h ≫ k) (deletionProjection_π X s p q)).trans
      ((gluedMap_π X s p hp hs hmin r x h t).trans (gluedLeg_other X s p r x t q.property.2)))

/-- The actual complete original subsource limit is the genuine pullback of its selected original matching map
  and remaining-source projection. -/
theorem subsetLimit_isPullback (X : J ⥤ C) (s : ObjectProperty J) (p : J) (hp : s p)
    (hs : IsUpperSet (Set.ofPred s)) (hmin : ∀ q, s q → q ≤ p → q = p) :
    IsPullback (limit.π (subsetDiagram X s) ⟨p, hp⟩) (deletionProjection X s p)
      (matchingMap X p) (deletionMatchingMap X s p hp hs) := by
  apply IsPullback.mk' (subset_matching_condition X s p hp hs)
  · intro T f g hx hr
    apply limit.hom_ext
    intro q
    by_cases hq : q.obj = p
    · have hqe : q = (⟨p, hp⟩ : s.FullSubcategory) := ObjectProperty.FullSubcategory.ext hq
      subst q
      exact hx
    · let d : (deletionObjects s p).FullSubcategory := ⟨q.obj, q.property, hq⟩
      have hd : deletionProjection X s p ≫ limit.π (deletionDiagram X s p) d =
          limit.π (subsetDiagram X s) q := deletionProjection_π X s p d
      exact (congrArg (fun k => f ≫ k) hd).symm.trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (fun k => k ≫ limit.π (deletionDiagram X s p) d) hr).trans
            ((Category.assoc _ _ _).trans (congrArg (fun k => g ≫ k) hd))))
  · intro T x r h
    exact ⟨gluedMap X s p hp hs hmin r x h, gluedMap_selected X s p hp hs hmin r x h,
      gluedMap_deletion X s p hp hs hmin r x h⟩

end CategoryTheory.Limits.PosetMinimalLimitGlue
