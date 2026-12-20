/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.RightExactLocalComparison
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.Coefficients
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Composition.Exactness

/-!
# Right-exact comparison of the original composition row

The first and second composition maps retain their original homology maps
through the local right-exact charts. The three charts give an isomorphism
from the functor image of their actual row to the row of mapped cofibers.
The latter is exact by the native composition triangle.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberComposition

open CategoryTheory Limits
open HomologicalComplex.CofiberCoefficients

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable {A B E : ChainComplex C ℤ} (α : A ⟶ B) (β : B ⟶ E)
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F] (i : ℤ)
local notation "FH" => F.mapHomologicalComplex (.down ℤ)

/-- The actual pair-composition coefficient chart gives its right-exact homology comparison. -/
def compositeRightExactIso
    (hg : (homotopyCofiber (α ≫ β)).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.obj ((homotopyCofiber (α ≫ β)).homology i) ≅
      (homotopyCofiber (FH.map α ≫ FH.map β)).homology i :=
  rightExactAtIso F (homotopyCofiber (α ≫ β)) i hg ≪≫
    (homologyFunctor D (.down ℤ) i).mapIso (compositeCoefficientIso α β F)

/-- The first original composition map retains its right-exact homology value. -/
@[reassoc]
theorem first_rightExact
    (hgα : (homotopyCofiber α).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgαβ : (homotopyCofiber (α ≫ β)).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.map (homologyMap (first α β) i) ≫ (compositeRightExactIso α β F i hgαβ).hom =
      (cofiberRightExactIso F α i hgα).hom ≫ homologyMap (first (FH.map α) (FH.map β)) i := by
  have hcoef := congrArg (fun f => homologyMap f i) (first_coefficients α β F)
  simp only [homologyMap_comp] at hcoef
  change F.map (homologyMap (first α β) i) ≫
      (rightExactAtIso F (homotopyCofiber (α ≫ β)) i hgαβ).hom ≫
        homologyMap (compositeCoefficientIso α β F).hom i =
    ((rightExactAtIso F (homotopyCofiber α) i hgα).hom ≫
      homologyMap (homotopyCofiber.mapHomologicalComplexObjIso α F).hom i) ≫ _
  rw [← Category.assoc, rightExactAtIso_naturality F i (first α β) hgα hgαβ,
    Category.assoc, hcoef]
  simp only [Category.assoc]

/-- The second original map has the same actual local coefficient characteristic. -/
@[reassoc]
theorem second_rightExact
    (hgαβ : (homotopyCofiber (α ≫ β)).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgβ : (homotopyCofiber β).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.map (homologyMap (second α β) i) ≫ (cofiberRightExactIso F β i hgβ).hom =
      (compositeRightExactIso α β F i hgαβ).hom ≫
        homologyMap (second (FH.map α) (FH.map β)) i := by
  have hcoef := congrArg (fun f => homologyMap f i) (second_coefficients α β F)
  simp only [homologyMap_comp] at hcoef
  change F.map (homologyMap (second α β) i) ≫
      (rightExactAtIso F (homotopyCofiber β) i hgβ).hom ≫
        homologyMap (homotopyCofiber.mapHomologicalComplexObjIso β F).hom i =
    ((rightExactAtIso F (homotopyCofiber (α ≫ β)) i hgαβ).hom ≫
      homologyMap (compositeCoefficientIso α β F).hom i) ≫ _
  rw [← Category.assoc, rightExactAtIso_naturality F i (second α β) hgαβ hgβ,
    Category.assoc, ← hcoef]
  simp only [Category.assoc]

/-- The three actual coefficient charts identify the complete first-second row. -/
def firstSecondRightExactIso
    (hgα : (homotopyCofiber α).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgαβ : (homotopyCofiber (α ≫ β)).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgβ : (homotopyCofiber β).d i ((ComplexShape.down ℤ).next i) = 0) :
    (ShortComplex.mk (homologyMap (first α β) i) (homologyMap (second α β) i)
      (first_second_homology_zero α β i)).map F ≅
    ShortComplex.mk (homologyMap (first (FH.map α) (FH.map β)) i)
      (homologyMap (second (FH.map α) (FH.map β)) i)
      (first_second_homology_zero (FH.map α) (FH.map β) i) :=
  ShortComplex.isoMk (cofiberRightExactIso F α i hgα)
    (compositeRightExactIso α β F i hgαβ) (cofiberRightExactIso F β i hgβ)
    (first_rightExact α β F i hgα hgαβ).symm
    (second_rightExact α β F i hgαβ hgβ).symm

/-- The actual coefficient image of this local first-second row is exact. -/
theorem mapped_first_second_exact
    (hgα : (homotopyCofiber α).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgαβ : (homotopyCofiber (α ≫ β)).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgβ : (homotopyCofiber β).d i ((ComplexShape.down ℤ).next i) = 0) :
    ((ShortComplex.mk (homologyMap (first α β) i) (homologyMap (second α β) i)
      (first_second_homology_zero α β i)).map F).Exact := by
  apply (ShortComplex.exact_iff_of_iso (firstSecondRightExactIso α β F i hgα hgαβ hgβ)).2
  simpa only [leftRow, add_sub_cancel_right] using
    leftRow_exact (FH.map α) (FH.map β) (i + 1)

/-- Original source classes retain their first-face value in the mapped exact row. -/
theorem first_rightExact_class {P : C} (x : P ⟶ (homotopyCofiber α).homology i)
    (hgα : (homotopyCofiber α).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgαβ : (homotopyCofiber (α ≫ β)).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.map (x ≫ homologyMap (first α β) i) ≫ (compositeRightExactIso α β F i hgαβ).hom =
      F.map x ≫ (cofiberRightExactIso F α i hgα).hom ≫
        homologyMap (first (FH.map α) (FH.map β)) i := by
  rw [F.map_comp, Category.assoc, first_rightExact α β F i hgα hgαβ]

end HomologicalComplex.CofiberComposition
