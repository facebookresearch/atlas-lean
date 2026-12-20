/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.TripleCoefficients
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Octahedral.HomologyFaces
public import MathlibExt.Algebra.Homology.HomotopyCofiber.RightExactLocalComparison

/-!
# Right-exact homology of the actual octahedral coefficient faces

The two native triple coefficient charts give right-exact homology charts
where the original outgoing differential is zero. The actual associator and
direct and iterated first faces commute with these charts, so original classes
have the same mapped face value.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberOctahedral

open CategoryTheory Limits
open HomologicalComplex.CofiberComposition HomologicalComplex.CofiberCoefficients

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A B E K : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E) (γ : E ⟶ K)
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] (i : ℤ)
local notation "FH" => F.mapHomologicalComplex (.down ℤ)

/-- The left-bracketed triple has its original right-exact homology chart. -/
def tripleLeftHomologyIso
    (hg : (homotopyCofiber ((α ≫ β) ≫ γ)).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.obj ((homotopyCofiber ((α ≫ β) ≫ γ)).homology i) ≅
      (homotopyCofiber ((FH.map α ≫ FH.map β) ≫ FH.map γ)).homology i :=
  rightExactAtIso F (homotopyCofiber ((α ≫ β) ≫ γ)) i hg ≪≫
    (homologyFunctor D (.down ℤ) i).mapIso (tripleLeftCoefficientIso α β γ F)

/-- The right-bracketed triple has the corresponding native right-exact chart. -/
def tripleRightHomologyIso
    (hg : (homotopyCofiber (α ≫ (β ≫ γ))).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.obj ((homotopyCofiber (α ≫ (β ≫ γ))).homology i) ≅
      (homotopyCofiber (FH.map α ≫ (FH.map β ≫ FH.map γ))).homology i :=
  rightExactAtIso F (homotopyCofiber (α ≫ (β ≫ γ))) i hg ≪≫
    (homologyFunctor D (.down ℤ) i).mapIso (tripleRightCoefficientIso α β γ F)

/-- The actual coefficient associator commutes with the two local homology charts. -/
@[reassoc]
theorem associator_rightExact
    (hgL : (homotopyCofiber ((α ≫ β) ≫ γ)).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgR : (homotopyCofiber (α ≫ (β ≫ γ))).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.map (homologyMap (associatorIso α β γ).hom i) ≫
        (tripleRightHomologyIso α β γ F i hgR).hom =
      (tripleLeftHomologyIso α β γ F i hgL).hom ≫
        homologyMap (associatorIso (FH.map α) (FH.map β) (FH.map γ)).hom i := by
  have hcoef := congrArg (fun f => homologyMap f i) (associator_coefficients α β γ F)
  simp only [homologyMap_comp] at hcoef
  change F.map (homologyMap (associatorIso α β γ).hom i) ≫
      (rightExactAtIso F (homotopyCofiber (α ≫ (β ≫ γ))) i hgR).hom ≫
        homologyMap (tripleRightCoefficientIso α β γ F).hom i =
    ((rightExactAtIso F (homotopyCofiber ((α ≫ β) ≫ γ)) i hgL).hom ≫
      homologyMap (tripleLeftCoefficientIso α β γ F).hom i) ≫ _
  rw [← Category.assoc,
    rightExactAtIso_naturality F i (associatorIso α β γ).hom hgL hgR,
    Category.assoc, hcoef]
  simp only [Category.assoc]

/-- The original direct first face has its actual right-exact mapped homology value. -/
@[reassoc]
theorem direct_first_rightExact
    (hgα : (homotopyCofiber α).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgR : (homotopyCofiber (α ≫ (β ≫ γ))).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.map (homologyMap (first α (β ≫ γ)) i) ≫
        (tripleRightHomologyIso α β γ F i hgR).hom =
      (cofiberRightExactIso F α i hgα).hom ≫
        homologyMap (first (FH.map α) (FH.map β ≫ FH.map γ)) i := by
  have hcoef := congrArg (fun f => homologyMap f i) (first_direct_coefficients α β γ F)
  simp only [homologyMap_comp] at hcoef
  change F.map (homologyMap (first α (β ≫ γ)) i) ≫
      (rightExactAtIso F (homotopyCofiber (α ≫ (β ≫ γ))) i hgR).hom ≫
        homologyMap (tripleRightCoefficientIso α β γ F).hom i =
    ((rightExactAtIso F (homotopyCofiber α) i hgα).hom ≫
      homologyMap (homotopyCofiber.mapHomologicalComplexObjIso α F).hom i) ≫ _
  rw [← Category.assoc, rightExactAtIso_naturality F i (first α (β ≫ γ)) hgα hgR,
    Category.assoc, hcoef]
  simp only [Category.assoc]

/-- The iterated original first-face route has the same right-exact coefficient readout. -/
theorem iterated_first_rightExact
    (hgα : (homotopyCofiber α).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgR : (homotopyCofiber (α ≫ (β ≫ γ))).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.map (homologyMap (first α β) i ≫ homologyMap (first (α ≫ β) γ) i ≫
      homologyMap (associatorIso α β γ).hom i) ≫
        (tripleRightHomologyIso α β γ F i hgR).hom =
      (cofiberRightExactIso F α i hgα).hom ≫
        homologyMap (first (FH.map α) (FH.map β ≫ FH.map γ)) i := by
  rw [first_homology_face]
  exact direct_first_rightExact α β γ F i hgα hgR

/-- The same face equality is detected on every original homology class map. -/
theorem original_class_rightExact {P : C} (x : P ⟶ (homotopyCofiber α).homology i)
    (hgα : (homotopyCofiber α).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgR : (homotopyCofiber (α ≫ (β ≫ γ))).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.map (x ≫ homologyMap (first α (β ≫ γ)) i) ≫
        (tripleRightHomologyIso α β γ F i hgR).hom =
      F.map x ≫ (cofiberRightExactIso F α i hgα).hom ≫
        homologyMap (first (FH.map α) (FH.map β ≫ FH.map γ)) i := by
  rw [F.map_comp, Category.assoc, direct_first_rightExact α β γ F i hgα hgR]

end HomologicalComplex.CofiberOctahedral
