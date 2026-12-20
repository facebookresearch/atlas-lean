/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Triangulated.TStructure.NegativeTruncationTower
public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedNegativeTruncationStability
public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# Limits of the stabilized truncation cohomology tower

An ordinary coefficient dimension bound makes the cohomology tower eventually
constant in each degree. The limit therefore exists and a projection to a
stable term is an isomorphism. Truncation projections also construct a natural
map from the cohomology of the total derived image to this limit.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- Total derived cohomology of the negative truncation tower is functorial in K. -/
def totalRightDerivedNegativeTruncationHomologyTower (i : ℤ) :
    DerivedCategory C ⥤ (ℕᵒᵖ ⥤ D) :=
  DerivedCategory.TStructure.t.negativeTruncationTower ⋙
    (Functor.whiskeringRight ℕᵒᵖ (DerivedCategory C) D).obj
      (RF ⋙ DerivedCategory.homologyFunctor D i)

/-- The coefficient dimension bound makes the tower constant beyond its degree threshold. -/
theorem totalRightDerivedNegativeTruncationHomologyTower_eventuallyConstant
    (d : ℕ) (hF : ∀ p : ℕ, d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ) (N : ℕ) (hN : (d : ℤ) - i ≤ (N : ℤ)) :
    ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K).IsEventuallyConstantTo
      (Opposite.op N) := by
  intro m f
  change IsIso ((DerivedCategory.homologyFunctor D i).map
    (RF.map ((DerivedCategory.TStructure.t.natTransTruncGEOfLE
      (-(m.unop : ℤ)) (-(N : ℤ))
      (neg_le_neg (Int.ofNat_le.mpr (leOfHom f.unop)))).app K)))
  exact F.isIso_totalRightDerived_negativeTruncation_transition
    d hF K i N m.unop (leOfHom f.unop) hN

/-- There is a stable index in each degree for every unbounded input complex. -/
theorem exists_totalRightDerivedNegativeTruncationHomologyTower_eventuallyConstant
    (d : ℕ) (hF : ∀ p : ℕ, d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ) :
    ∃ N : ℕ, ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K).
      IsEventuallyConstantTo (Opposite.op N) := by
  obtain ⟨N, hN⟩ := F.exists_eventual_totalRightDerived_negativeTruncation_stability d hF K i
  refine ⟨N, ?_⟩
  intro m f
  change IsIso ((DerivedCategory.homologyFunctor D i).map
    (RF.map ((DerivedCategory.TStructure.t.natTransTruncGEOfLE
      (-(m.unop : ℤ)) (-(N : ℤ))
      (neg_le_neg (Int.ofNat_le.mpr (leOfHom f.unop)))).app K)))
  exact hN N le_rfl m.unop (leOfHom f.unop)

/-- Eventual constancy constructs the limit without a completeness assumption on D. -/
theorem hasLimit_totalRightDerivedNegativeTruncationHomologyTower
    (d : ℕ) (hF : ∀ p : ℕ, d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ) :
    HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K) := by
  obtain ⟨N, hN⟩ :=
    F.exists_totalRightDerivedNegativeTruncationHomologyTower_eventuallyConstant d hF K i
  exact hN.hasLimit

/-- Projection from the limit to a term past the stability threshold is invertible. -/
theorem isIso_totalRightDerivedNegativeTruncationHomology_limit_projection
    (d : ℕ) (hF : ∀ p : ℕ, d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ) (N : ℕ) (hN : (d : ℤ) - i ≤ (N : ℤ))
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)] :
    IsIso (limit.π ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)
      (Opposite.op N)) :=
  (F.totalRightDerivedNegativeTruncationHomologyTower_eventuallyConstant d hF K i N hN).
    isIso_π_of_isLimit (limit.isLimit _)

/-- Applying total derived cohomology to truncation projections gives the comparison cone. -/
def totalRightDerivedNegativeTruncationHomologyCone (i : ℤ) (K : DerivedCategory C) :
    Cone ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K) :=
  (RF ⋙ DerivedCategory.homologyFunctor D i).mapCone
    (DerivedCategory.TStructure.t.negativeTruncationCone K)

/-- The comparison cone induces a map to the cohomology tower's limit. -/
def cohomologyToNegativeTruncationLimit (i : ℤ) (K : DerivedCategory C)
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)] :
    (DerivedCategory.homologyFunctor D i).obj (RF.obj K) ⟶
      limit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K) :=
  limit.lift _ (F.totalRightDerivedNegativeTruncationHomologyCone i K)

/-- Each component of the comparison map is the derived truncation projection. -/
@[reassoc]
theorem cohomologyToNegativeTruncationLimit_projection (i : ℤ) (K : DerivedCategory C)
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)] (n : ℕᵒᵖ) :
    F.cohomologyToNegativeTruncationLimit i K ≫
      limit.π ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K) n =
        (DerivedCategory.homologyFunctor D i).map
          (RF.map ((DerivedCategory.TStructure.t.truncGEπ (-(n.unop : ℤ))).app K)) :=
  limit.lift_π _ n

/-- The comparison to the limit commutes with every morphism of unbounded complexes. -/
theorem cohomologyToNegativeTruncationLimit_naturality (i : ℤ)
    {K L : DerivedCategory C} (f : K ⟶ L)
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj K)]
    [HasLimit ((F.totalRightDerivedNegativeTruncationHomologyTower i).obj L)] :
    (DerivedCategory.homologyFunctor D i).map (RF.map f) ≫
      F.cohomologyToNegativeTruncationLimit i L =
        F.cohomologyToNegativeTruncationLimit i K ≫
          limMap ((F.totalRightDerivedNegativeTruncationHomologyTower i).map f) := by
  apply limit.hom_ext
  intro n
  simp only [Category.assoc, cohomologyToNegativeTruncationLimit_projection,
    limMap_π, cohomologyToNegativeTruncationLimit_projection_assoc]
  change (RF ⋙ DerivedCategory.homologyFunctor D i).map f ≫
      (RF ⋙ DerivedCategory.homologyFunctor D i).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(n.unop : ℤ))).app L) =
    (RF ⋙ DerivedCategory.homologyFunctor D i).map
        ((DerivedCategory.TStructure.t.truncGEπ (-(n.unop : ℤ))).app K) ≫
      (RF ⋙ DerivedCategory.homologyFunctor D i).map
        ((DerivedCategory.TStructure.t.truncGE (-(n.unop : ℤ))).map f)
  rw [← (RF ⋙ DerivedCategory.homologyFunctor D i).map_comp,
    ← (RF ⋙ DerivedCategory.homologyFunctor D i).map_comp,
    (DerivedCategory.TStructure.t.truncGEπ (-(n.unop : ℤ))).naturality f]

end CategoryTheory.Functor
