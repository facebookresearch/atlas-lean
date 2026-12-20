/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.FiniteDimensionHighTruncationNatIso
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusUnboundedComparison

/-!
# Finite lower truncation for total derived cohomology

The canonical bounded-below-to-total comparison transports the earned finite
lower-truncation isomorphism to the total right-derived functor. Its
forward map is the total derived image of the projection
`K → τ≥(i-d) K`. The Grothendieck condition supplies K-injective resolutions;
no comparison isomorphism or lower-tail vanishing is supplied as a premise.
-/

@[expose] public section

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

/-- The computed comparison of bounded-below and total cohomology,
formed directly from the canonical derived-functor isomorphism. -/
noncomputable def totalFiniteCohomologyComparison (i : ℤ) :
    F.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor D i ≅
      DerivedCategory.Plus.ι ⋙ RF ⋙ DerivedCategory.homologyFunctor D i :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight F.rightDerivedFunctorPlusTotalIso
      (DerivedCategory.homologyFunctor D i) ≪≫ Functor.associator _ _ _

/-- The total cohomology is naturally unchanged by discarding the
canonical degrees below `i-d`, under the primitive coefficient dimension bound. -/
noncomputable def totalFiniteDimensionHighTruncationIso (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A)) (i : ℤ) :
    DerivedCategory.Plus.ι ⋙ RF ⋙ DerivedCategory.homologyFunctor D i ≅
      DerivedCategory.Plus.TStructure.t.truncGE (i-(d : ℤ)) ⋙
        DerivedCategory.Plus.ι ⋙ RF ⋙ DerivedCategory.homologyFunctor D i :=
  (F.totalFiniteCohomologyComparison i).symm ≪≫
    F.finiteDimensionHighTruncationIso d hF i ≪≫
      Functor.isoWhiskerLeft (DerivedCategory.Plus.TStructure.t.truncGE (i-(d : ℤ)))
        (F.totalFiniteCohomologyComparison i)

/-- The transported isomorphism reads the total-derived projection
as its forward map, rather than an outcome-equivalent replacement morphism. -/
theorem totalFiniteDimensionHighTruncationIso_hom_app (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (i : ℤ) (K : DerivedCategory.Plus C) :
    (F.totalFiniteDimensionHighTruncationIso d hF i).hom.app K =
      (DerivedCategory.homologyFunctor D i).map
        (RF.map (DerivedCategory.Plus.ι.map
          ((DerivedCategory.Plus.TStructure.t.truncGEπ (i-(d : ℤ))).app K))) := by
  simp only [totalFiniteDimensionHighTruncationIso, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, Functor.isoWhiskerLeft_hom, whiskerLeft_app, Category.assoc,
    F.finiteDimensionHighTruncationIso_hom_app]
  let π := (DerivedCategory.Plus.TStructure.t.truncGEπ (i-(d : ℤ))).app K
  have hn := (F.totalFiniteCohomologyComparison i).hom.naturality π
  have h := congrArg (fun q => (F.totalFiniteCohomologyComparison i).inv.app K ≫ q) hn
  simpa only [Functor.comp_map, Category.assoc, Iso.inv_hom_id_app_assoc] using h

end CategoryTheory.Functor
