/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalComplexExact
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import MathlibExt.Algebra.Category.ModuleCat.ExactFilteredColimits

/-!
# Sequential colimits of cochain complex tensor products

The totalization of a bicomplex of modules preserves sequential colimits. The graded
pushforward description computes this preservation in each total degree. Evaluation
in both degrees of the tensor bicomplex then shows that tensoring on the right by a
fixed cochain complex preserves sequential colimits, including for unbounded complexes.
The colimit comparison is natural in the right factor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

local instance : HasExactColimitsOfShape ℕ (ModuleCat.{u} R) :=
  ModuleCat.hasExactFilteredColimitsOfShape.{u, u, 0, 0} R ℕ

/-- The native module bicomplex total functor preserves sequential colimits by its actual
graded pushforward description. No finite-fiber condition is imposed on total degrees. -/
theorem totalFunctor_preservesSequentialColimits :
    PreservesColimitsOfShape ℕ
      (HomologicalComplex₂.totalFunctor (ModuleCat.{u} R)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro i
  let E := HomologicalComplex₂.toGradedObjectFunctor (ModuleCat.{u} R)
    (ComplexShape.up ℤ) (ComplexShape.up ℤ) ⋙
      GradedObject.map (ModuleCat.{u} R)
        (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) ⋙
          GradedObject.eval i
  let : PreservesColimitsOfShape ℕ E := by
    let : PreservesColimitsOfShape ℕ (GradedObject.map (ModuleCat.{u} R)
        (ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ))) :=
      GradedObject.preservesColimitsOfShape_map ℕ _
    infer_instance
  exact preservesColimitsOfShape_of_natIso
    (HomologicalComplex₂.totalFunctorCompEvalIso (C := ModuleCat.{u} R)
      (c₁ := ComplexShape.up ℤ) (c₂ := ComplexShape.up ℤ) (c₁₂ := ComplexShape.up ℤ) i).symm

/-- The actual tensor bicomplex with a fixed unbounded coefficient preserves sequential
colimits, because every doubly evaluated functor is a native module tensor functor. -/
theorem tensorBicomplexRight_preservesSequentialColimits (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    PreservesColimitsOfShape ℕ
      (((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex
        (ComplexShape.up ℤ) (ComplexShape.up ℤ)).flip.obj L) := by
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro i
  apply HomologicalComplex.preservesColimitsOfShape_of_eval
  intro j
  change PreservesColimitsOfShape ℕ
    (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℤ) i ⋙ tensorRight (L.X j))
  infer_instance

/-- Tensoring an actual cochain complex on the right with any fixed unbounded coefficient
complex preserves sequential colimits. -/
theorem tensorRight_preservesSequentialColimits (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    PreservesColimitsOfShape ℕ ((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L) := by
  let c := ComplexShape.up ℤ
  let T := HomologicalComplex₂.totalFunctor (ModuleCat.{u} R) c c c
  let B := (curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex c c
  let e : ((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L) ≅ B.flip.obj L ⋙ T :=
    NatIso.ofComponents
      (fun K => Iso.refl (((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L).obj K))
      (fun {K K'} f => by
        simp only [Iso.refl_hom]
        change HomologicalComplex₂.total.map (((B.map f).app L) ≫ (B.obj K').map (𝟙 L)) c =
          HomologicalComplex₂.total.map ((B.map f).app L) c
        rw [(B.obj K').map_id L, Category.comp_id])
  letI : PreservesColimitsOfShape ℕ (B.flip.obj L) :=
    tensorBicomplexRight_preservesSequentialColimits L
  letI : PreservesColimitsOfShape ℕ T := totalFunctor_preservesSequentialColimits
  exact preservesColimitsOfShape_of_natIso e.symm

/-- The actual preserved-colimit comparison for tensoring with a fixed unbounded complex. -/
def tensorRightColimitIso
    (F : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    colimit F ⊗ L ≅ colimit (F ⋙ (curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L) := by
  letI := tensorRight_preservesSequentialColimits L
  exact preservesColimitIso ((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L) F

private theorem preservesColimitIso_whiskerLeft_hom_naturality
    {C D : Type*} [Category* C] [Category* D] [HasColimitsOfShape ℕ C] [HasColimitsOfShape ℕ D]
    (F : ℕ ⥤ C) {G G' : C ⥤ D} [PreservesColimit F G] [PreservesColimit F G']
    (α : G ⟶ G') :
    α.app (colimit F) ≫ (preservesColimitIso G' F).hom =
      (preservesColimitIso G F).hom ≫
        (colim (J := ℕ) (C := D)).map (CategoryTheory.Functor.whiskerLeft F α) := by
  apply (cancel_epi (preservesColimitIso G F).inv).1
  apply colimit.hom_ext
  intro n
  simp only [Iso.inv_hom_id_assoc]
  calc
    _ = G.map (colimit.ι F n) ≫ α.app (colimit F) ≫ (preservesColimitIso G' F).hom :=
      ι_preservesColimitIso_inv_assoc (G := G) (F := F) n _
    _ = α.app (F.obj n) ≫ G'.map (colimit.ι F n) ≫ (preservesColimitIso G' F).hom :=
      α.naturality_assoc (colimit.ι F n) _
    _ = α.app (F.obj n) ≫ colimit.ι (F ⋙ G') n := by rw [ι_preservesColimitIso_hom]
    _ = _ := by
      change α.app (F.obj n) ≫ colimit.ι (F ⋙ G') n =
        colimit.ι (F ⋙ G) n ≫ colimMap (CategoryTheory.Functor.whiskerLeft F α)
      exact (ι_colimMap (CategoryTheory.Functor.whiskerLeft F α) n).symm

/-- The tensor-colimit comparison is natural in every actual coefficient-complex map. -/
theorem tensorRightColimitIso_naturality (F : ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ)
    {L L' : CochainComplex (ModuleCat.{u} R) ℤ} (f : L ⟶ L') :
    (colimit F ◁ f) ≫ (tensorRightColimitIso F L').hom =
      (tensorRightColimitIso F L).hom ≫
        (colim (J := ℕ) (C := CochainComplex (ModuleCat.{u} R) ℤ)).map
          (CategoryTheory.Functor.whiskerLeft F
            ((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.map f)) := by
  let G : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
    (curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L
  let G' : CochainComplex (ModuleCat.{u} R) ℤ ⥤ CochainComplex (ModuleCat.{u} R) ℤ :=
    (curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L'
  let α : G ⟶ G' := (curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.map f
  let η : F ⋙ G ⟶ F ⋙ G' := CategoryTheory.Functor.whiskerLeft F α
  letI : PreservesColimitsOfShape ℕ G := tensorRight_preservesSequentialColimits L
  letI : PreservesColimitsOfShape ℕ G' := tensorRight_preservesSequentialColimits L'
  change α.app (colimit F) ≫ (preservesColimitIso G' F).hom =
    (preservesColimitIso G F).hom ≫ (colim (J := ℕ) (C := CochainComplex (ModuleCat.{u} R) ℤ)).map η
  exact preservesColimitIso_whiskerLeft_hom_naturality F α

end ModuleCat.DerivedTensor
