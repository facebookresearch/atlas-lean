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
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Tensor exactness for degreewise split cochain sequences

A degreewise split short complex of cochain complexes of modules remains short exact
after tensoring with a fixed cochain complex. Evaluating both degrees of the tensor
bicomplex reduces the claim to preservation of split sequences by the additive module
tensor functors. Exact coproducts in module categories then give short exactness of the
actual total complexes, including unbounded complexes.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor

variable {R : Type u} [CommRing R]

/-- Fix the second actual complex in the native tensor bicomplex construction. -/
abbrev tensorBicomplexRight (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  ((curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).flip.obj L

/-- The tensor bicomplex with a fixed right factor sends zero cochain maps to zero. -/
instance tensorBicomplexRight_preservesZeroMorphisms (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (tensorBicomplexRight L).PreservesZeroMorphisms where
  map_zero K K' := by
    apply HomologicalComplex.hom_ext
    intro i
    apply HomologicalComplex.hom_ext
    intro j
    let T := curriedTensor (ModuleCat.{u} R)
    change (T.map ((0 : K ⟶ K').f i)).app (L.X j) =
      (0 : (T.obj (K.X i)).obj (L.X j) ⟶ (T.obj (K'.X i)).obj (L.X j))
    rw [HomologicalComplex.zero_f, T.map_zero, CategoryTheory.Limits.zero_app]

private def tensorRightIsoTotal (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L) ≅
      tensorBicomplexRight L ⋙ HomologicalComplex₂.totalFunctor (ModuleCat.{u} R)
        (ComplexShape.up ℤ) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  NatIso.ofComponents
    (fun K => Iso.refl (((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L).obj K))
    (fun {K K'} f => by
      simp only [Iso.refl_hom]
      let c := ComplexShape.up ℤ
      let B := (curriedTensor (ModuleCat.{u} R)).mapBifunctorHomologicalComplex c c
      change HomologicalComplex₂.total.map (((B.map f).app L) ≫ (B.obj K').map (𝟙 L)) c =
        HomologicalComplex₂.total.map ((B.map f).app L) c
      rw [(B.obj K').map_id L, Category.comp_id])

/-- Tensoring cochain complexes with a fixed right factor preserves zero maps. -/
instance tensorComplexRight_preservesZeroMorphisms (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    ((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L).PreservesZeroMorphisms :=
  CategoryTheory.Functor.preservesZeroMorphisms_of_iso (tensorRightIsoTotal L).symm

/-- Actual degree splittings remain short exact after forming the tensor bicomplex with an
arbitrary unbounded coefficient complex. Both module degrees are evaluated explicitly. -/
theorem tensorBicomplexRight_shortExact_of_degreewiseSplit
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ))
    (hS : ∀ i : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{u} R)
      (ComplexShape.up ℤ) i)).Splitting) (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (S.map (tensorBicomplexRight L)).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  change ((S.map (HomologicalComplex.eval (ModuleCat.{u} R)
    (ComplexShape.up ℤ) i)).map (tensorRight (L.X j))).ShortExact
  exact ((hS i).map (tensorRight (L.X j))).shortExact

/-- Tensoring a degreewise-split actual cochain sequence with any unbounded coefficient
complex is short exact. Module AB4 supplies exact coproducts over every infinite total fiber. -/
theorem tensorRight_shortExact_of_degreewiseSplit
    (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ))
    (hS : ∀ i : ℤ, (S.map (HomologicalComplex.eval (ModuleCat.{u} R)
      (ComplexShape.up ℤ) i)).Splitting) (L : CochainComplex (ModuleCat.{u} R) ℤ) :
    (S.map ((curriedTensor (CochainComplex (ModuleCat.{u} R) ℤ)).flip.obj L)).ShortExact := by
  let c := ComplexShape.up ℤ
  let T := HomologicalComplex₂.totalFunctor (ModuleCat.{u} R) c c c
  have hB := tensorBicomplexRight_shortExact_of_degreewiseSplit S hS L
  have hT : (S.map (tensorBicomplexRight L ⋙ T)).ShortExact := by
    rw [ShortComplex.map_comp]
    exact HomologicalComplex₂.totalFunctor_map_shortExact_of_exact_fibers _ hB
  exact ShortComplex.shortExact_of_iso (S.mapNatIso (tensorRightIsoTotal L).symm) hT
end ModuleCat.DerivedTensor
