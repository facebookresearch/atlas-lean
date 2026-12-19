/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeFunctorComplexAssembly
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence

/-!
# Original weak sequence views of native complex assembly

Native ShortComplex.functorEquivalence gives the sequence-valued
diagram view. Native complex assembly and degree evaluation retain
the original family objects and maps. The actual twofold view
commutes on objects, original row maps and original sequence maps.
Only zero morphisms are required; no exactness or comparison
isomorphism is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uJ vJ uD vD uI

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

variable {J : Type uJ} [Category.{vJ} J]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {ι : Type uI} {c : ComplexShape ι}

local instance assembly_preservesZeroMorphisms :
    (functorToComplexOfFunctors (J := J) (D := D) (c := c)).PreservesZeroMorphisms where
  map_zero F G := by
    apply hom_ext
    intro i
    apply NatTrans.ext
    funext j
    rfl

/-- The native sequence-valued view retains the original degreewise assembly of every row. -/
theorem ofFunctorSequenceView_obj
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι) :
    (ShortComplex.functorEquivalence J D).functor.obj
      ((S.map functorToComplexOfFunctors).map (eval (J ⥤ D) c i)) =
      ((ShortComplex.functorEquivalence J (HomologicalComplex D c)).functor.obj S) ⋙
        (eval D c i).mapShortComplex := by
  rfl

/-- Native sequence-valued degree evaluation retains each original family row. -/
theorem ofFunctorSequenceView_obj_at
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι) (j : J) :
    ((ShortComplex.functorEquivalence J D).functor.obj
      ((S.map functorToComplexOfFunctors).map (eval (J ⥤ D) c i))).obj j =
      (S.map ((evaluation J (HomologicalComplex D c)).obj j)).map (eval D c i) := by
  rfl

/-- Native sequence-valued degree evaluation retains actual original index maps of rows. -/
theorem ofFunctorSequenceView_index_map
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι)
    {j j' : J} (u : j ⟶ j') :
    ((ShortComplex.functorEquivalence J D).functor.obj
      ((S.map functorToComplexOfFunctors).map (eval (J ⥤ D) c i))).map u =
      (eval D c i).mapShortComplex.map
        (S.mapNatTrans ((evaluation J (HomologicalComplex D c)).map u)) := by
  rfl

/-- The actual twofold native view retains every original morphism of family sequences. -/
theorem ofFunctorSequenceView_row_map
    {S T : ShortComplex (J ⥤ HomologicalComplex D c)}
    (a : S ⟶ T) (i : ι) (j : J) :
    ((ShortComplex.functorEquivalence J D).functor.map
      ((eval (J ⥤ D) c i).mapShortComplex.map
        (functorToComplexOfFunctors.mapShortComplex.map a))).app j =
      (eval D c i).mapShortComplex.map
        (((evaluation J (HomologicalComplex D c)).obj j).mapShortComplex.map a) := by
  rfl

/-- Original sequence-valued source maps retain the actual twofold native index
naturality square. -/
theorem ofFunctorSequenceView_source_index_square
    {S T : ShortComplex (J ⥤ HomologicalComplex D c)}
    (a : S ⟶ T) (i : ι) {j j' : J} (u : j ⟶ j') :
    ((ShortComplex.functorEquivalence J D).functor.obj
        ((S.map functorToComplexOfFunctors).map (eval (J ⥤ D) c i))).map u ≫
      ((ShortComplex.functorEquivalence J D).functor.map
        ((eval (J ⥤ D) c i).mapShortComplex.map
          (functorToComplexOfFunctors.mapShortComplex.map a))).app j' =
      ((ShortComplex.functorEquivalence J D).functor.map
        ((eval (J ⥤ D) c i).mapShortComplex.map
          (functorToComplexOfFunctors.mapShortComplex.map a))).app j ≫
        ((ShortComplex.functorEquivalence J D).functor.obj
          ((T.map functorToComplexOfFunctors).map (eval (J ⥤ D) c i))).map u :=
  NatTrans.naturality _ u

/-- Native original sequence views retain the first actual source map in every degree and object. -/
theorem ofFunctorSequenceView_f_app
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι) (j : J) :
    (((ShortComplex.functorEquivalence J D).functor.obj
      ((S.map functorToComplexOfFunctors).map (eval (J ⥤ D) c i))).obj j).f =
      (S.f.app j).f i := rfl

/-- Native original sequence views retain the second actual source map in every
degree and object. -/
theorem ofFunctorSequenceView_g_app
    (S : ShortComplex (J ⥤ HomologicalComplex D c)) (i : ι) (j : J) :
    (((ShortComplex.functorEquivalence J D).functor.obj
      ((S.map functorToComplexOfFunctors).map (eval (J ⥤ D) c i))).obj j).g =
      (S.g.app j).f i := rfl

end HomologicalComplex
