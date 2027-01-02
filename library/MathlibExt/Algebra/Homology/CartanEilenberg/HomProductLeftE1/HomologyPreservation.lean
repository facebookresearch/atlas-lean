/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.OppositeCoyonedaHomology
public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductAugmentation
public import MathlibExt.Algebra.Homology.FirstQuadrantTotalQuasiIso
public import MathlibExt.Algebra.Homology.TotalComplexDownNat
public import MathlibExt.Algebra.Homology.FlipHomologyEvaluation
public import MathlibExt.Algebra.Homology.Functor
public import MathlibExt.Algebra.Homology.ProjectiveInjectiveHomTotalComparison
public import MathlibExt.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Opposites
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Projective

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v u

namespace CategoryTheory.ProjectiveResolution

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {C : Type u} [Category.{v} C] [Abelian C]

theorem oppositeHomColumns_preservesHomology (K : ChainComplex C ℕ)
    (hK : ∀ u, Projective (K.X u)) : (oppositeHomColumns K).PreservesHomology := by
  apply Functor.preservesHomology_of_map_exact
  intro S hS
  apply HomologicalComplex.exact_of_degreewise_exact
  intro u
  let F := (preadditiveCoyoneda.obj (op (K.X u))).op
  letI : F.PreservesHomology := oppositeCoyoneda_preservesHomology (K.X u) (hK u)
  change (S.map F).Exact
  exact hS.map F

theorem groupedHomBicomplex_preservesHomology (K : ChainComplex C ℕ)
    (hK : ∀ u, Projective (K.X u)) : (groupedHomBicomplex K).PreservesHomology := by
  let H := oppositeHomColumns K
  letI : H.PreservesHomology := oppositeHomColumns_preservesHomology K hK
  refine Functor.preservesHomology_of_map_exact (groupedHomBicomplex K) ?_
  intro S hS
  apply HomologicalComplex.exact_of_degreewise_exact
  intro n
  change ((S.map (HomologicalComplex.eval Cᵒᵖ cN n)).map H).Exact
  exact (hS.map (HomologicalComplex.eval Cᵒᵖ cN n)).map H

end CategoryTheory.ProjectiveResolution
