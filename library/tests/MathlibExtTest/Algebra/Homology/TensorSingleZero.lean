/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import MathlibExt.Algebra.Homology.TensorSingleZero

/-!
# Tests for tensor products with degree-zero single complexes
-/

set_option autoImplicit false
set_option warningAsError true

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace HomologicalComplex

variable {R : Type u} [CommRing R]
variable (K : ChainComplex (ModuleCat.{u} R) ℕ) (A : ModuleCat.{u} R)

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

example :
    tensorObj K ((ChainComplex.single₀ (ModuleCat.{u} R)).obj A) ≅
      (((tensoringRight (ModuleCat.{u} R)).obj A).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K :=
  tensorObjSingleZeroIso K A

example (n : ℕ) :
    ιTensorObj K ((ChainComplex.single₀ (ModuleCat.{u} R)).obj A)
        n 0 n rfl ≫
        (tensorObjSingleZeroIso K A).hom.f n =
      𝟙 (K.X n) ⊗ₘ
        (singleObjXSelf (ComplexShape.down ℕ) 0 A).hom :=
  ιTensorObj_comp_tensorObjSingleZeroIso_hom K A n

example {K' : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ K') :
    tensorHom f (𝟙 ((ChainComplex.single₀ (ModuleCat.{u} R)).obj A)) ≫
        (tensorObjSingleZeroIso K' A).hom =
      (tensorObjSingleZeroIso K A).hom ≫
        (((tensoringRight (ModuleCat.{u} R)).obj A).mapHomologicalComplex
          (ComplexShape.down ℕ)).map f :=
  tensorObjSingleZeroIso_hom_naturality₁ f A

example {A' : ModuleCat.{u} R} (a : A ⟶ A') :
    tensorHom (𝟙 K) ((ChainComplex.single₀ (ModuleCat.{u} R)).map a) ≫
        (tensorObjSingleZeroIso K A').hom =
      (tensorObjSingleZeroIso K A).hom ≫
        (NatTrans.mapHomologicalComplex
          ((tensoringRight (ModuleCat.{u} R)).map a)
          (ComplexShape.down ℕ)).app K :=
  tensorObjSingleZeroIso_hom_naturality₂ K a

/-- The degree-zero comparison commutes with simultaneous chain and coefficient maps. -/
public theorem tensor_single_zero_naturality_client
    {K' : ChainComplex (ModuleCat.{u} R) ℕ}
    {A' : ModuleCat.{u} R} (f : K ⟶ K') (a : A ⟶ A') :
    tensorHom f ((ChainComplex.single₀ (ModuleCat.{u} R)).map a) ≫
        (tensorObjSingleZeroIso K' A').hom =
      (tensorObjSingleZeroIso K A).hom ≫
        (((tensoringRight (ModuleCat.{u} R)).obj A).mapHomologicalComplex
          (ComplexShape.down ℕ)).map f ≫
        (NatTrans.mapHomologicalComplex
          ((tensoringRight (ModuleCat.{u} R)).map a)
          (ComplexShape.down ℕ)).app K' :=
  tensorObjSingleZeroIso_hom_naturality f a

end HomologicalComplex

end
