/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyCriteria
public import MathlibExt.Algebra.Homology.PointwiseRestrictionHomologyReflection

/-!
# Original index changes and native complex assembly coherence

Precomposition uses native whiskeringLeft. Assembly commutes with this
actual index change and with its original natural transformations.
Native mapped-complex naturality gives the original source square.
An additive coefficient preserves these original map equations, while
surjective object coverage reflects actual family quasi-isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK vK uJ vJ uD vD uE vE uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {K : Type uK} [Category.{vK} K]
  {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Preadditive D]
  {ι : Type uI} {c : ComplexShape ι}
  (L : K ⥤ J)

local notation "P" => (Functor.whiskeringLeft K J D).obj L

/-- Actual precomposition of an assembled complex is assembly of the original precomposed family. -/
theorem mapHomologicalComplex_ofFunctor_precompose (F : J ⥤ HomologicalComplex D c) :
    (P.mapHomologicalComplex c).obj (ofFunctor F) = ofFunctor (L ⋙ F) := by
  rfl

/-- Actual precomposition retains every original natural-transformation component under assembly. -/
theorem mapHomologicalComplex_ofFunctorMap_precompose
    {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) :
    (P.mapHomologicalComplex c).map (ofFunctorMap a) =
      ofFunctorMap (whiskerLeft L a) := by
  rfl

variable {L} {M : K ⥤ J} (a : L ⟶ M)

/-- Native complex index transformation agrees with assembly of the original whiskered map. -/
theorem ofFunctorMap_indexTransformation (F : J ⥤ HomologicalComplex D c) :
    ofFunctorMap (whiskerRight a F) =
      (NatTrans.mapHomologicalComplex
        ((Functor.whiskeringLeft K J D).map a) c).app (ofFunctor F) := by
  rfl

/-- Original naturality gives the actual source square for an index transformation of families. -/
theorem ofFunctorMap_indexTransformation_source_square
    {F G : J ⥤ HomologicalComplex D c} (b : F ⟶ G) :
    (((Functor.whiskeringLeft K J D).obj L).mapHomologicalComplex c).map
        (ofFunctorMap b) ≫ ofFunctorMap (whiskerRight a G) =
      ofFunctorMap (whiskerRight a F) ≫
        (((Functor.whiskeringLeft K J D).obj M).mapHomologicalComplex c).map
          (ofFunctorMap b) := by
  simpa only [] using NatTrans.mapHomologicalComplex_naturality
    ((Functor.whiskeringLeft K J D).map a) (ofFunctorMap b)

/-- The original native index-map component is the actual original structure map in each degree. -/
theorem ofFunctorMap_indexTransformation_f_app
    (F : J ⥤ HomologicalComplex D c) (i : ι) (k : K) :
    ((ofFunctorMap (whiskerRight a F)).f i).app k = (F.map (a.app k)).f i := rfl

variable {E : Type uE} [Category.{vE} E] [Preadditive E]
  (H : D ⥤ E) [H.Additive]

/--
Actual additive coefficient mapping preserves the original index-transformation assembly square.
-/
theorem map_ofFunctorMap_indexTransformation
    (F : J ⥤ HomologicalComplex D c) :
    (((Functor.whiskeringRight K D E).obj H).mapHomologicalComplex c).map
        (ofFunctorMap (whiskerRight a F)) =
      ofFunctorMap (whiskerRight a (F ⋙ H.mapHomologicalComplex c)) := by
  rfl

/-- The actual mapped index-map component is the coefficient image of the original component. -/
theorem map_ofFunctorMap_indexTransformation_f_app
    (F : J ⥤ HomologicalComplex D c) (i : ι) (k : K) :
    (((((Functor.whiskeringRight K D E).obj H).mapHomologicalComplex c).map
        (ofFunctorMap (whiskerRight a F))).f i).app k =
      H.map ((F.map (a.app k)).f i) := rfl

end HomologicalComplex

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {K : Type uK} [Category.{vK} K]
  {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  (L : K ⥤ J) {F G : J ⥤ HomologicalComplex D c}

/--
Actual surjective object coverage reflects quasi-isomorphism of an assembled original family
map.
-/
theorem ofFunctorMap_precomposition_quasiIso_iff
    (hL : Function.Surjective L.obj) (a : F ⟶ G) :
    QuasiIso (ofFunctorMap (whiskerLeft L a)) ↔ QuasiIso (ofFunctorMap a) := by
  rw [ofFunctorMap_quasiIso_iff, ofFunctorMap_quasiIso_iff]
  constructor
  · intro h j
    obtain ⟨k, rfl⟩ := hL j
    exact h k
  · intro h k
    exact h (L.obj k)

/-- Actual surjective object coverage reflects zero of the original assembled homology map. -/
theorem ofFunctorMap_precomposition_homologyMap_zero_iff
    (hL : Function.Surjective L.obj) (a : F ⟶ G) (i : ι) :
    homologyMap (ofFunctorMap (whiskerLeft L a)) i = 0 ↔
      homologyMap (ofFunctorMap a) i = 0 := by
  simpa only [] using ShortComplex.homologyMap_restriction_zero_iff L hL
    ((shortComplexFunctor (J ⥤ D) c i).map (ofFunctorMap a))

end HomologicalComplex
