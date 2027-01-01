/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.HomProductLeftE1.HomologyPreservation

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂

universe v u

namespace CategoryTheory.ProjectiveResolution

local notation "cN" => ComplexShape.down ℕ
local notation "cZ" => ComplexShape.down ℤ

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem downNatTotalFunctor_preservesHomology
    {D : Type u} [Category.{v} D] [Abelian D] [HasFiniteBiproducts D] :
    (totalFunctor D cN cN cN).PreservesHomology := by
  let T := totalFunctor D cN cN cN
  letI : PreservesFiniteLimits T :=
    HomologicalComplex₂.totalFunctor_preservesFiniteLimits
      (C := D) (c₁ := cN) (c₂ := cN) (c₁₂ := cN)
  letI : PreservesFiniteColimits T :=
    HomologicalComplex₂.totalFunctor_preservesFiniteColimits
      (C := D) (c₁ := cN) (c₂ := cN) (c₁₂ := cN)
  exact Functor.preservesHomologyOfExact T

theorem groupedHomTotal_preservesHomology (K : ChainComplex C ℕ)
    (hK : ∀ u, Projective (K.X u)) : (groupedHomTotal K).PreservesHomology := by
  let B := groupedHomBicomplex K
  let T := totalFunctor (AddCommGrpCat.{v}ᵒᵖ) cN cN cN
  letI : B.PreservesHomology := groupedHomBicomplex_preservesHomology K hK
  letI : HasFiniteBiproducts (AddCommGrpCat.{v}ᵒᵖ) :=
    HasFiniteBiproducts.of_hasFiniteProducts (C := AddCommGrpCat.{v}ᵒᵖ)
  letI : T.PreservesHomology :=
    downNatTotalFunctor_preservesHomology (D := AddCommGrpCat.{v}ᵒᵖ)
  refine Functor.preservesHomology_of_map_exact (groupedHomTotal K) ?_
  intro S hS
  change ((S.map B).map T).Exact
  exact (hS.map B).map T

end CategoryTheory.ProjectiveResolution
