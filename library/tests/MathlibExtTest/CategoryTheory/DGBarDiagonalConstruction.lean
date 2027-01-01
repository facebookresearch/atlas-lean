/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.DGBarDiagonalConstruction

open CategoryTheory Opposite
open MathlibExt.DGSource MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

universe u
variable {k : Type u} [Field k] (C : DGCat k) (D : EnvelopingModuleModel (diagonal C))
  (F : FreeDiagonalSystem C)

noncomputable example : BarDiagonalModel D F := dg_bar_diagonal k C D F

example : IsCofibrantModule (dg_bar_diagonal k C D F).module :=
  (dg_bar_diagonal k C D F).cofibrant

example (x : C) (y : Cᵒᵖ) (r : ℤ) :
    Function.Surjective ((moduleComponent (dg_bar_diagonal k C D F).augmentation
      (moduleIndex C C x y)).f r) :=
  ((dg_bar_diagonal k C D F).trivialFibration (moduleIndex C C x y)).2 r

-- An odd arrow acting on a length-one summand must pick up a minus sign.
open CochainComplex.HomComplex in
example (x x' : C) (y y' : Cᵒᵖ) (v : PathVertices C 1) (r : ℤ)
    (a : DGHom k 1 (moduleIndex C C x y) (moduleIndex C C x' y'))
    (z : ((F.free 1 v).module.toEnrichedFunctor.obj (moduleIndex C C x y)).X (r + 1)) :
    let B := dg_bar_diagonal k C D F
    (B.termIso x' y' (r + 1)).hom
      (((B.module.toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v r (r + 1) rfl)
        ((B.termIso x y r).inv (includeFreeDiagonal F 1 v x y r z))) =
    -includeFreeDiagonal F 1 v x' y' (r + 1)
      ((((F.free 1 v).module.toEnrichedFunctor.dgMap 1 a : Cochain _ _ 1).v
        (r + 1) (r + 1 + 1) rfl) z) := by
  have h := (dg_bar_diagonal k C D F).action_eq x x' y y' 1 r 1 v a z
  rw [show ((↑(1 : ℕ) : ℤ) * 1).negOnePow = -1 by simp, Units.neg_smul, one_smul] at h
  exact h

-- The inclusion in a positive column is killed before any homology is taken.
example (x : C) (y : Cᵒᵖ) (n : ℕ) (r : ℤ)
    (z : (diagonalBarTerm C (n + 1) x y).X (r + ↑(n + 1 : ℕ))) :
    diagonalAugmentation C x y r (includeDiagonal C x y r (n + 1) z) = 0 :=
  MathlibExt.CategoryTheory.DGBar.aug_succ x y n _ r rfl z
