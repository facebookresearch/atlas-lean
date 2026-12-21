/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.CyclesComplex
public import Mathlib.Algebra.Homology.Additive

/-!
# Zero-differential models and zero-morphism coefficients

Identity components compare the mapped original zero-differential model with the
model of the mapped graded family. The comparison is natural in graded maps and
coefficient transformations and respects the native functor comparisons.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD w

namespace HomologicalComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {ι : Type w} {c : ComplexShape ι} (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Identity components give the coefficient comparison for an arbitrary graded family. -/
def zeroDifferentialCoefficientIso (H : ι → C) :
    (F.mapHomologicalComplex c).obj ((zeroDifferentialFunctor c).obj H) ≅
      (zeroDifferentialFunctor c).obj (fun i => F.obj (H i)) :=
  Hom.isoOfComponents (fun _ => Iso.refl _) (by
    intro i j h
    change (𝟙 _) ≫ (0 : F.obj (H i) ⟶ F.obj (H j)) =
      F.map (0 : H i ⟶ H j) ≫ 𝟙 _
    rw [F.map_zero, Category.id_comp, Category.comp_id])

/-- The comparison has identity forward components at every original degree. -/
@[simp]
lemma zeroDifferentialCoefficientIso_hom_f (H : ι → C) (i : ι) :
    (zeroDifferentialCoefficientIso (c := c) F H).hom.f i = 𝟙 (F.obj (H i)) := rfl

/-- The comparison has identity inverse components at every original degree. -/
@[simp]
lemma zeroDifferentialCoefficientIso_inv_f (H : ι → C) (i : ι) :
    (zeroDifferentialCoefficientIso (c := c) F H).inv.f i = 𝟙 (F.obj (H i)) := rfl

/-- The comparison retains every original graded-family map. -/
lemma zeroDifferentialCoefficientIso_naturality {A B : ι → C}
    (f : ∀ i, A i ⟶ B i) :
    (F.mapHomologicalComplex c).map ((zeroDifferentialFunctor c).map f) ≫
        (zeroDifferentialCoefficientIso F B).hom =
      (zeroDifferentialCoefficientIso F A).hom ≫
        (zeroDifferentialFunctor c).map (fun i => F.map (f i)) := by
  apply HomologicalComplex.hom_ext
  intro i
  change F.map (f i) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (f i)
  rw [Category.comp_id, Category.id_comp]

/-- The original coefficient transformation gives the native zero-model square. -/
lemma zeroDifferentialCoefficientIso_natTrans (G : C ⥤ D) [G.PreservesZeroMorphisms]
    (α : F ⟶ G) (H : ι → C) :
    (NatTrans.mapHomologicalComplex α c).app ((zeroDifferentialFunctor c).obj H) ≫
        (zeroDifferentialCoefficientIso G H).hom =
      (zeroDifferentialCoefficientIso F H).hom ≫
        (zeroDifferentialFunctor c).map (fun i => α.app (H i)) := by
  apply HomologicalComplex.hom_ext
  intro i
  change α.app (H i) ≫ 𝟙 _ = 𝟙 _ ≫ α.app (H i)
  rw [Category.comp_id, Category.id_comp]

/-- Identity coefficients give the existing native complex-functor identity comparison. -/
lemma zeroDifferentialCoefficientIso_id (H : ι → C) :
    zeroDifferentialCoefficientIso (𝟭 C) H =
      (Functor.mapHomologicalComplexIdIso C c).app ((zeroDifferentialFunctor c).obj H) := by
  apply Iso.ext
  apply HomologicalComplex.hom_ext
  intro i
  rfl

/-- Composition of coefficient comparisons follows the native complex-functor comparison. -/
lemma zeroDifferentialCoefficientIso_comp {E : Type*} [Category* E] [HasZeroMorphisms E]
    (G : D ⥤ E) [G.PreservesZeroMorphisms] (H : ι → C) :
    (G.mapHomologicalComplex c).map (zeroDifferentialCoefficientIso F H).hom ≫
        (zeroDifferentialCoefficientIso G (fun i => F.obj (H i))).hom =
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).app
          ((zeroDifferentialFunctor c).obj H)).hom ≫
        (zeroDifferentialCoefficientIso (F ⋙ G) H).hom := by
  apply HomologicalComplex.hom_ext
  intro i
  change G.map (𝟙 (F.obj (H i))) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
  rw [G.map_id, Category.id_comp]

end HomologicalComplex
