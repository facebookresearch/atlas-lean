/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RightExactHomologyAt
public import MathlibExt.Algebra.Homology.HomotopyCofiber.ArrowCoefficientNaturality

/-!
# The native cofiber comparison at a right-exact homology degree

A zero outgoing differential identifies the homology of a cofiber with its
incoming cokernel. The local right-exact chart followed by the native additive
cofiber chart gives the comparison with the cofiber of the mapped arrow.
Original arrow squares and target inclusions retain their naturality equations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC uD vD

namespace HomologicalComplex.CofiberCoefficients

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
variable {D : Type uD} [Category.{vD} D] [Abelian D]
variable (F : C ⥤ D) [F.Additive] [PreservesFiniteColimits F]
variable {A B A' B' : ChainComplex C ℤ} (φ : A ⟶ B) (i : ℤ)
local notation "FH" => F.mapHomologicalComplex (.down ℤ)

/-- The right-exact chart compares the original cofiber homology with the native mapped cofiber. -/
def cofiberRightExactIso
    (hg : (homotopyCofiber φ).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.obj ((homotopyCofiber φ).homology i) ≅
      (homotopyCofiber (FH.map φ)).homology i :=
  rightExactAtIso F (homotopyCofiber φ) i hg ≪≫
    (homologyFunctor D (.down ℤ) i).mapIso (homotopyCofiber.mapHomologicalComplexObjIso φ F)

/-- The original target inclusion has its actual right-exact homology characteristic. -/
@[reassoc]
theorem cofiberRightExactIso_inr
    (hgB : B.d i ((ComplexShape.down ℤ).next i) = 0)
    (hg : (homotopyCofiber φ).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.map (homologyMap (homotopyCofiber.inr φ) i) ≫ (cofiberRightExactIso F φ i hg).hom =
      (rightExactAtIso F B i hgB).hom ≫ homologyMap (homotopyCofiber.inr (FH.map φ)) i := by
  change F.map (homologyMap (homotopyCofiber.inr φ) i) ≫
      (rightExactAtIso F (homotopyCofiber φ) i hg).hom ≫
        homologyMap (homotopyCofiber.mapHomologicalComplexObjIso φ F).hom i = _
  rw [← Category.assoc,
    rightExactAtIso_naturality F i (homotopyCofiber.inr φ) hgB hg, Category.assoc,
    ← homologyMap_comp, homotopyCofiber.inr_mapHomologicalComplexObjIso_hom]

/-- Every original arrow square induces the right-exact cofiber homology square. -/
@[reassoc]
theorem cofiberRightExactIso_naturality (ψ : A' ⟶ B') (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (hgφ : (homotopyCofiber φ).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgψ : (homotopyCofiber ψ).d i ((ComplexShape.down ℤ).next i) = 0) :
    F.map (homologyMap (homotopyCofiber.mapArrowHom φ ψ
      (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) i) ≫
        (cofiberRightExactIso F ψ i hgψ).hom =
      (cofiberRightExactIso F φ i hgφ).hom ≫
        homologyMap (homotopyCofiber.mapArrowHom (FH.map φ) (FH.map ψ)
          (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (FH.mapArrow.map a)) i := by
  have hcoef := congrArg (fun f => homologyMap f i)
    (cofiberCoefficientIso_arrow_naturality (H := F) (φ := φ) (ψ := ψ) a)
  simp only [homologyMap_comp] at hcoef
  change F.map (homologyMap (homotopyCofiber.mapArrowHom φ ψ
      (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) i) ≫
        (rightExactAtIso F (homotopyCofiber ψ) i hgψ).hom ≫
          homologyMap (homotopyCofiber.mapHomologicalComplexObjIso ψ F).hom i =
      ((rightExactAtIso F (homotopyCofiber φ) i hgφ).hom ≫
        homologyMap (homotopyCofiber.mapHomologicalComplexObjIso φ F).hom i) ≫ _
  rw [← Category.assoc, rightExactAtIso_naturality F i
    (homotopyCofiber.mapArrowHom φ ψ
      (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) hgφ hgψ,
    Category.assoc, hcoef]
  simp only [Category.assoc]

/-- The inverse coefficient chart commutes with the same constructed arrow maps. -/
@[reassoc]
theorem cofiberRightExactIso_inv_naturality (ψ : A' ⟶ B') (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (hgφ : (homotopyCofiber φ).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgψ : (homotopyCofiber ψ).d i ((ComplexShape.down ℤ).next i) = 0) :
    homologyMap (homotopyCofiber.mapArrowHom (FH.map φ) (FH.map ψ)
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (FH.mapArrow.map a)) i ≫
      (cofiberRightExactIso F ψ i hgψ).inv =
    (cofiberRightExactIso F φ i hgφ).inv ≫
      F.map (homologyMap (homotopyCofiber.mapArrowHom φ ψ
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) i) := by
  apply (cancel_epi (cofiberRightExactIso F φ i hgφ).hom).1
  rw [← Category.assoc, ← cofiberRightExactIso_naturality F φ i ψ a hgφ hgψ,
    Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]

/-- The actual mapped-arrow homology map is conjugate to the functor image of the original map. -/
theorem cofiberRightExactIso_mapped_arrow (ψ : A' ⟶ B') (a : Arrow.mk φ ⟶ Arrow.mk ψ)
    (hgφ : (homotopyCofiber φ).d i ((ComplexShape.down ℤ).next i) = 0)
    (hgψ : (homotopyCofiber ψ).d i ((ComplexShape.down ℤ).next i) = 0) :
    homologyMap (homotopyCofiber.mapArrowHom (FH.map φ) (FH.map ψ)
      (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) (FH.mapArrow.map a)) i =
    (cofiberRightExactIso F φ i hgφ).inv ≫
      F.map (homologyMap (homotopyCofiber.mapArrowHom φ ψ
        (fun j => ⟨j + 1, by simp [ComplexShape.down_Rel]⟩) a) i) ≫
        (cofiberRightExactIso F ψ i hgψ).hom := by
  apply (cancel_epi (cofiberRightExactIso F φ i hgφ).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (cofiberRightExactIso_naturality F φ i ψ a hgφ hgψ).symm

end HomologicalComplex.CofiberCoefficients
