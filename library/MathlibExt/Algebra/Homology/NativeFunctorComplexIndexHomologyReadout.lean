/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexHomologyDiagramIso
public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Native index changes retain original homology readout

Precomposition preserves the actual finite limit and colimit diagrams.
Its native homology chart followed by the original family readout is
the readout of the precomposed family. The compatibility follows from
the actual published native composition chart, including its local
homology dictionaries and type-level HasHomology instance.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uK vK uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {K : Type uK} [Category.{vK} K]
  {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {ι : Type uI} {c : ComplexShape ι}
  (L : K ⥤ J) (F : J ⥤ HomologicalComplex D c) (i : ι)

local notation "P" => (Functor.whiskeringLeft K J D).obj L

/-- Native finite-diagram preservation earns the original index homology chart. -/
def ofFunctorIndexHomologyIso :
    (ofFunctor (L ⋙ F)).homology i ≅ P.obj ((ofFunctor F).homology i) :=
  ((ofFunctor F).sc i).mapHomologyIso P

/-- Native original precomposition and family readout give the actual composite homology chart. -/
def ofFunctorIndexHomologyReadoutIso :
    (ofFunctor (L ⋙ F)).homology i ≅ L ⋙ F ⋙ homologyFunctor D c i :=
  ofFunctorIndexHomologyIso L F i ≪≫ P.mapIso (ofFunctorHomologyIso F i)

/-- The original composite index readout retains its actual two native maps. -/
theorem ofFunctorIndexHomologyReadoutIso_hom :
    (ofFunctorIndexHomologyReadoutIso L F i).hom =
      (ofFunctorIndexHomologyIso L F i).hom ≫
        P.map (ofFunctorHomologyIso F i).hom := rfl

/-- The inverse original index readout retains the actual maps in the native reversed order. -/
theorem ofFunctorIndexHomologyReadoutIso_inv :
    (ofFunctorIndexHomologyReadoutIso L F i).inv =
      P.map (ofFunctorHomologyIso F i).inv ≫
        (ofFunctorIndexHomologyIso L F i).inv := rfl

/-- Native composition proves compatibility with the actual precomposed original family readout. -/
theorem ofFunctorHomologyIso_precompose_hom :
    (ofFunctorHomologyIso (L ⋙ F) i).hom =
      (ofFunctorIndexHomologyReadoutIso L F i).hom := by
  apply NatTrans.ext
  funext k
  let E := (evaluation K D).obj k
  let S := (ofFunctor F).sc i
  change ((S.map P).mapHomologyIso E).inv =
    E.map (S.mapHomologyIso P).hom ≫ (S.mapHomologyIso (P ⋙ E)).inv
  rw [ShortComplex.mapHomologyIso_comp_inv S P E]
  simp only [Category.assoc, ← E.map_comp, Iso.hom_inv_id, E.map_id, Category.id_comp]

/-- The original precomposed family readout agrees with the actual composite native isomorphism. -/
theorem ofFunctorHomologyIso_precompose :
    ofFunctorHomologyIso (L ⋙ F) i = ofFunctorIndexHomologyReadoutIso L F i := by
  apply Iso.ext
  exact ofFunctorHomologyIso_precompose_hom L F i

variable {F} {G : J ⥤ HomologicalComplex D c}

/-- Actual original source maps retain naturality of the native index homology chart. -/
theorem ofFunctorIndexHomologyIso_hom_naturality (a : F ⟶ G) :
    homologyMap (ofFunctorMap (whiskerLeft L a)) i ≫
        (ofFunctorIndexHomologyIso L G i).hom =
      (ofFunctorIndexHomologyIso L F i).hom ≫
        P.map (homologyMap (ofFunctorMap a) i) := by
  simpa only [] using ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor (J ⥤ D) c i).map (ofFunctorMap a)) P

/-- The inverse original index chart retains source naturality using the same actual maps. -/
theorem ofFunctorIndexHomologyIso_inv_naturality (a : F ⟶ G) :
    P.map (homologyMap (ofFunctorMap a) i) ≫
        (ofFunctorIndexHomologyIso L G i).inv =
      (ofFunctorIndexHomologyIso L F i).inv ≫
        homologyMap (ofFunctorMap (whiskerLeft L a)) i := by
  simpa only [] using ShortComplex.mapHomologyIso_inv_naturality
    ((shortComplexFunctor (J ⥤ D) c i).map (ofFunctorMap a)) P

end HomologicalComplex
