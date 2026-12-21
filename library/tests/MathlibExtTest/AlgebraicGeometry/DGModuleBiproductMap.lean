/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.DGModuleBiproductMap

/-! Composing block maps preserves both specified summands without identifying either model
with a chosen biproduct in the category of modules. -/

open CategoryTheory MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGModuleBiproductModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

example {k : Type*} [Field k] (C : DGCat k) (A B D E F G : RightModule k C)
    (P : ModuleBiproductModel A B) (Q : ModuleBiproductModel D E)
    (S : ModuleBiproductModel F G) (f : A ⟶ D) (g : B ⟶ E) (u : D ⟶ F) (v : E ⟶ G) :
    let m := dg_module_biproduct_map k C A B D E P Q f g
    let n := dg_module_biproduct_map k C D E F G Q S u v
    P.inl ≫ m.map ≫ n.map = (f ≫ u) ≫ S.inl ∧ P.inr ≫ m.map ≫ n.map = (g ≫ v) ≫ S.inr := by
  dsimp only
  constructor
  · rw [← Category.assoc, ModuleBiproductMapModel.inl_eq, Category.assoc,
      ModuleBiproductMapModel.inl_eq, Category.assoc]
  · rw [← Category.assoc, ModuleBiproductMapModel.inr_eq, Category.assoc,
      ModuleBiproductMapModel.inr_eq, Category.assoc]

open Opposite CategoryTheory.Limits

example {k : Type*} [Field k] (C : DGCat k) (A B D E : RightModule k C)
    (P : ModuleBiproductModel A B) (Q : ModuleBiproductModel D E) (f : A ⟶ D) (g : B ⟶ E)
    (x : Cᵒᵖ) :
    let m := dg_module_biproduct_map k C A B D E P Q f g
    moduleComponent (P.inl ≫ m.map ≫ Q.snd) x = 0 := by
  dsimp only
  rw [← Category.assoc, ModuleBiproductMapModel.inl_eq, moduleComponent_comp, moduleComponent_comp,
    Q.snd_eq, ← Category.assoc, Category.assoc (moduleComponent f x) (moduleComponent Q.inl x),
    Q.inl_eq, Category.assoc, biprod.inl_snd, comp_zero]
