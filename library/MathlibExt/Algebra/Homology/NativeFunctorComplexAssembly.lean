/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Functor

/-!
# Actual assembly of a functor of complexes

Native HomologicalComplex.asFunctor supplies one direction of the
complex-of-functors comparison. The reverse direction assembles the
original objects, differentials and maps degree by degree using native
evaluation. Both the diagram category and complex shape are arbitrary;
zero morphisms suffice for the construction.
-/

@[expose] public section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {ι : Type uI} {c : ComplexShape ι}

/--
Assemble the original degree functors and differential transformations from a functor of
complexes.
-/
def ofFunctor (F : J ⥤ HomologicalComplex D c) : HomologicalComplex (J ⥤ D) c where
  X i := F ⋙ eval D c i
  d i k :=
    { app := fun j => (F.obj j).d i k
      naturality := fun j j' u => (F.map u).comm i k }
  shape := by
    intro i k h
    apply NatTrans.ext
    funext j
    exact (F.obj j).shape i k h
  d_comp_d' := by
    intro i k l _ _
    apply NatTrans.ext
    funext j
    exact (F.obj j).d_comp_d i k l

/-- Assemble the original components of a natural transformation of complexes. -/
def ofFunctorMap {F G : J ⥤ HomologicalComplex D c} (a : F ⟶ G) :
    ofFunctor F ⟶ ofFunctor G where
  f i :=
    { app := fun j => (a.app j).f i
      naturality := by
        intro j j' u
        exact congrArg (fun b => b.f i) (a.naturality u) }
  comm' := by
    intro i k _
    apply NatTrans.ext
    funext j
    exact (a.app j).comm i k

/--
Original functors and natural transformations assemble functorially into complexes of functors.
-/
def functorToComplexOfFunctors :
    (J ⥤ HomologicalComplex D c) ⥤ HomologicalComplex (J ⥤ D) c where
  obj F := ofFunctor F
  map a := ofFunctorMap a
  map_id := by
    intro F
    apply hom_ext
    intro i
    apply NatTrans.ext
    funext j
    rfl
  map_comp := by
    intro F G H a b
    apply hom_ext
    intro i
    apply NatTrans.ext
    funext j
    rfl

/-- Assembly retains each original complex object at its degree and diagram object. -/
theorem ofFunctor_X_obj (F : J ⥤ HomologicalComplex D c) (i : ι) (j : J) :
    ((ofFunctor F).X i).obj j = (F.obj j).X i := rfl

/-- Assembly retains each original differential as the actual natural component. -/
theorem ofFunctor_d_app (F : J ⥤ HomologicalComplex D c) (i k : ι) (j : J) :
    ((ofFunctor F).d i k).app j = (F.obj j).d i k := rfl

/-- The assembled degree functor uses the original structure map of the complex-valued functor. -/
theorem ofFunctor_X_map (F : J ⥤ HomologicalComplex D c) (i : ι)
    {j j' : J} (u : j ⟶ j') :
    ((ofFunctor F).X i).map u = (F.map u).f i := rfl

/-- Assembly retains every original natural-transformation component at every degree. -/
theorem ofFunctorMap_f_app {F G : J ⥤ HomologicalComplex D c}
    (a : F ⟶ G) (i : ι) (j : J) :
    ((ofFunctorMap a).f i).app j = (a.app j).f i := rfl

end HomologicalComplex
