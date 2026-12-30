/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ProjectiveBifunctorBalanceNaturality
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.RingTheory.Flat.Basic

/-!
# Projective-input exactness for the heterogeneous tensor bifunctor

The general biadditive balance proof needs homology preservation only at
fixed projective inputs. A projective module is flat. Flat lTensor and
rTensor preserve every short-complex exactness equation, so the native
exact-functor criterion supplies PreservesHomology for those partial
functors. No flatness of either resolved module is assumed.

This certificate enables the general proof directly and replaces the
tensor-specific positive-degree and degree-zero augmentation arguments.
The ring and both module carrier universes remain independent.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat

variable (R : Type u) [CommRing R]

/-- A flat fixed first input makes the heterogeneous tensor partial functor
preserve homology, by the actual flat tensor exactness theorem. -/
theorem tensorBifunctorAt_left_preservesHomology_of_flat
    (M : ModuleCat.{v} R) [Module.Flat R M] :
    ((tensorBifunctorAt R : ModuleCat.{v} R ⥤ ModuleCat.{w} R ⥤
      ModuleCat.{max v w} R).obj M).PreservesHomology := by
  let F : ModuleCat.{w} R ⥤ ModuleCat.{max v w} R := (tensorBifunctorAt R).obj M
  change F.PreservesHomology
  apply ((Functor.exact_tfae F).out 2 3).mp
  intro S hS
  have hExact : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mpr
  change Function.Exact (TensorProduct.map (LinearMap.id : M →ₗ[R] M) S.f.hom)
    (TensorProduct.map (LinearMap.id : M →ₗ[R] M) S.g.hom)
  exact Module.Flat.lTensor_exact M hExact

/-- A flat fixed second input makes the flipped heterogeneous partial
functor preserve homology, through the original right tensor maps. -/
theorem tensorBifunctorAt_right_preservesHomology_of_flat
    (M : ModuleCat.{w} R) [Module.Flat R M] :
    ((tensorBifunctorAt R : ModuleCat.{v} R ⥤ ModuleCat.{w} R ⥤
      ModuleCat.{max v w} R).flip.obj M).PreservesHomology := by
  let F : ModuleCat.{v} R ⥤ ModuleCat.{max v w} R := (tensorBifunctorAt R).flip.obj M
  change F.PreservesHomology
  apply ((Functor.exact_tfae F).out 2 3).mp
  intro S hS
  have hExact : Function.Exact S.f.hom S.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mp hS
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mpr
  change Function.Exact (TensorProduct.map S.f.hom (LinearMap.id : M →ₗ[R] M))
    (TensorProduct.map S.g.hom (LinearMap.id : M →ₗ[R] M))
  exact Module.Flat.rTensor_exact M hExact

/-- The standard projective-partial exactness hypotheses for balance are
earned from projectivity of the fixed tensor input in each variable. -/
instance tensorBifunctorAt_projectivePartialExact
    [Small.{v} R] [Small.{w} R] :
    Functor.ProjectivePartialExact
      (tensorBifunctorAt R : ModuleCat.{v} R ⥤ ModuleCat.{w} R ⥤
        ModuleCat.{max v w} R) where
  second := fun P [hP : Projective P] => by
    let _ : Module.Flat R P := inferInstance
    exact tensorBifunctorAt_left_preservesHomology_of_flat R P
  first := fun Q [hQ : Projective Q] => by
    let _ : Module.Flat R Q := inferInstance
    exact tensorBifunctorAt_right_preservesHomology_of_flat R Q

end ModuleCat
