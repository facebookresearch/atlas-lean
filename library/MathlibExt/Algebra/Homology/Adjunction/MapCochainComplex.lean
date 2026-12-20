/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Adjunctions on cochain complexes

An adjunction between additive coefficient functors induces an adjunction on
unbounded cochain complexes. Its unit and counit are the termwise images of the
coefficient unit and counit, with the canonical identity-functor comparison.
-/

@[expose] public noncomputable section

namespace CategoryTheory

universe uC uD vC vD

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Preadditive C] [Preadditive D] {L : D ⥤ C} {G : C ⥤ D}
  [L.Additive] [G.Additive]

/-- Termwise unit and counit construct the adjunction between mapped cochain complexes. -/
def Adjunction.mapCochainComplex (h : L ⊣ G) :
    L.mapHomologicalComplex (ComplexShape.up ℤ) ⊣
      G.mapHomologicalComplex (ComplexShape.up ℤ) where
  unit := (Functor.mapHomologicalComplexIdIso D (ComplexShape.up ℤ)).inv ≫
    h.unit.mapHomologicalComplex (ComplexShape.up ℤ)
  counit := h.counit.mapHomologicalComplex (ComplexShape.up ℤ) ≫
    (Functor.mapHomologicalComplexIdIso C (ComplexShape.up ℤ)).hom
  left_triangle_components K := by
    ext i
    simpa [Functor.mapHomologicalComplex, Functor.mapHomologicalComplexIdIso,
      NatTrans.mapHomologicalComplex] using h.left_triangle_components (K.X i)
  right_triangle_components I := by
    ext i
    simpa [Functor.mapHomologicalComplex, Functor.mapHomologicalComplexIdIso,
      NatTrans.mapHomologicalComplex] using h.right_triangle_components (I.X i)

end CategoryTheory
