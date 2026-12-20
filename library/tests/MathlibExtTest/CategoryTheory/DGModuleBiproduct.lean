/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGModuleBiproduct

/-! The two rows of the biproduct matrix and its projective lifting property. -/

open CategoryTheory CategoryTheory.Limits Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open WantedExt.AlgebraicGeometry.DGInductionDiagramFoundationsWanted

example {k : Type*} [Field k] (C : DGCat k) (M N : DGDerivedModules k C) (x : Cᵒᵖ) :
    let P := dg_module_biproduct k C M N
    moduleComponent (P.inl ≫ P.fst) x = 𝟙 _ ∧ moduleComponent (P.inl ≫ P.snd) x = 0 ∧
      moduleComponent (P.inr ≫ P.fst) x = 0 ∧ moduleComponent (P.inr ≫ P.snd) x = 𝟙 _ := by
  intro P
  simp [moduleComponent_comp, P.fst_eq, P.snd_eq, ← Category.assoc, P.inl_eq, P.inr_eq]

example {k : Type*} [Field k] (C : DGCat k) (M N : DGDerivedModules k C)
    {V W : RightModule k C} (p : V ⟶ W) (hp : IsModuleTrivialFibration p)
    (f : (dg_module_biproduct k C M N).module ⟶ W) :
    ∃ g : (dg_module_biproduct k C M N).module ⟶ V, g ≫ p = f :=
  (dg_module_biproduct k C M N).cofibrant V W p hp f
