/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.FirstQuadrantFiltrationDiagram

/-!
# Filtered objects from canonical partial totals

A bicomplex map acts on every partial-total stage by the existing partialTotalHom map.
Its natural square with the full total gives a morphism of filtered objects. The
construction preserves the original independent category universes and finite-coproduct
hypotheses, and uses no parallel stage-map implementation.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteCoproducts C]
variable {K L M : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

/-- In a preadditive category with finite coproducts,
the total complex with its canonical partial-total filtration. -/
noncomputable def horizontalTotalFilteredObject
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) :
    CategoryTheory.FilteredObject (ChainComplex C ℕ) ℕ where
  X := K.total (ComplexShape.down ℕ)
  filtration := horizontalTotalFiltration K

/-- In a preadditive category with finite coproducts,
a bicomplex map induces its full-total map and the canonical partial-total stage maps. -/
noncomputable def horizontalTotalFilteredObjectMap (f : K ⟶ L) :
    horizontalTotalFilteredObject K ⟶ horizontalTotalFilteredObject L :=
  CategoryTheory.FilteredObject.homMk (total.map f (ComplexShape.down ℕ))
    (fun p => K.partialTotalHom f p)
    (fun p => K.partialTotalHom_ι_naturality f p)

@[simp]
theorem horizontalTotalFilteredObjectMap_hom (f : K ⟶ L) :
    (horizontalTotalFilteredObjectMap f).hom = total.map f (ComplexShape.down ℕ) := rfl

@[simp]
theorem horizontalTotalFilteredObjectMap_natTrans_app (f : K ⟶ L) (p : ℕ) :
    (horizontalTotalFilteredObjectMap f).natTrans.app p = K.partialTotalHom f p := rfl

/-- In a preadditive category with finite coproducts,
canonical partial-total filtrations are functorial in the bicomplex. -/
noncomputable def horizontalTotalFilteredObjectFunctor :
    HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) ⥤
      CategoryTheory.FilteredObject (ChainComplex C ℕ) ℕ where
  obj := horizontalTotalFilteredObject
  map := horizontalTotalFilteredObjectMap
  map_id K := by
    apply CategoryTheory.FilteredObject.hom_ext
    exact total.map_id K (ComplexShape.down ℕ)
  map_comp f g := by
    apply CategoryTheory.FilteredObject.hom_ext
    exact total.map_comp f g (ComplexShape.down ℕ)

end HomologicalComplex₂

end
