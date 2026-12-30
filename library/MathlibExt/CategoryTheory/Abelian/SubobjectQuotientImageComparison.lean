/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.CokernelComparisonOfEpi
public import MathlibExt.CategoryTheory.Abelian.MonoSubobjectPullbackSup

/-!
# Quotients of image subobjects

For a morphism whose kernel lies in the smaller of two nested subobjects,
the quotient of their images is isomorphic to the original quotient. The
comparison map is induced by the two chosen image-factorization projections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Subobject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] {X Y : C} (p : X ⟶ Y)

/-- The actual native image-factorization projection is epic. -/
theorem imageFactorisation_projection_epi (A : Subobject X) :
    Epi ((Subobject.imageFactorisation p A).F.e) := by
  letI : StrongEpi ((Subobject.imageFactorisation p A).F.e) :=
    strongEpi_of_strongEpiMonoFactorisation
      (Abelian.imageStrongEpiMonoFactorisation (A.arrow ≫ p))
      (Subobject.imageFactorisation p A).isImage
  infer_instance

/-- The projection to the image of a subobject commutes with the inclusions and the map `p`. -/
@[reassoc (attr := simp)]
theorem imageFactorisation_projection_arrow (A : Subobject X) :
    (Subobject.imageFactorisation p A).F.e ≫ ((Subobject.«exists» p).obj A).arrow =
      A.arrow ≫ p := by
  simpa only [Subobject.imageFactorisation_F_m] using (Subobject.imageFactorisation p A).F.fac

variable (B A : Subobject X) (hBA : B ≤ A) (hk : kernelSubobject p ≤ B)

/-- The native image projections preserve the original contained-subobject inclusion. -/
theorem subobjectQuotientImageSquare :
    Subobject.ofLE B A hBA ≫ (Subobject.imageFactorisation p A).F.e =
      (Subobject.imageFactorisation p B).F.e ≫
        Subobject.ofLE ((Subobject.«exists» p).obj B) ((Subobject.«exists» p).obj A)
          ((Subobject.existsPullbackAdj p).gc.monotone_l hBA) := by
  let imgA : Subobject Y := (Subobject.«exists» p).obj A
  let imgB : Subobject Y := (Subobject.«exists» p).obj B
  let eA : (A : C) ⟶ (imgA : C) := (Subobject.imageFactorisation p A).F.e
  let eB : (B : C) ⟶ (imgB : C) := (Subobject.imageFactorisation p B).F.e
  have hImg : imgB ≤ imgA := (Subobject.existsPullbackAdj p).gc.monotone_l hBA
  let inc : (B : C) ⟶ (A : C) := Subobject.ofLE B A hBA
  let imgInc : (imgB : C) ⟶ (imgA : C) := Subobject.ofLE imgB imgA hImg
  letI : Mono imgA.arrow := Subobject.arrow_mono imgA
  have hA : eA ≫ imgA.arrow = A.arrow ≫ p := imageFactorisation_projection_arrow p A
  have hB : eB ≫ imgB.arrow = B.arrow ≫ p := imageFactorisation_projection_arrow p B
  have hi : inc ≫ A.arrow = B.arrow := Subobject.ofLE_arrow hBA
  have hImgInc : imgInc ≫ imgA.arrow = imgB.arrow := Subobject.ofLE_arrow hImg
  have hleft : (inc ≫ eA) ≫ imgA.arrow = B.arrow ≫ p :=
    (Category.assoc inc eA imgA.arrow).trans
      ((congrArg (fun k : (A : C) ⟶ Y => inc ≫ k) hA).trans
        ((Category.assoc inc A.arrow p).symm.trans
          (congrArg (fun k : (B : C) ⟶ X => k ≫ p) hi)))
  have hright : (eB ≫ imgInc) ≫ imgA.arrow = B.arrow ≫ p :=
    (Category.assoc eB imgInc imgA.arrow).trans
      ((congrArg (fun k : (imgB : C) ⟶ Y => eB ≫ k) hImgInc).trans hB)
  change inc ≫ eA = eB ≫ imgInc
  exact (cancel_mono imgA.arrow).mp (hleft.trans hright.symm)

include hk in
/-- The actual restricted image projection has its kernel inside the original
smaller subobject, by the given fixed-map kernel containment. -/
theorem subobjectQuotientImageKernel_le :
    kernelSubobject ((Subobject.imageFactorisation p A).F.e) ≤ Subobject.mk (Subobject.ofLE B A hBA) := by
  let imgA : Subobject Y := (Subobject.«exists» p).obj A
  let eA : (A : C) ⟶ (imgA : C) := (Subobject.imageFactorisation p A).F.e
  letI : Mono imgA.arrow := Subobject.arrow_mono imgA
  have hA : eA ≫ imgA.arrow = A.arrow ≫ p := imageFactorisation_projection_arrow p A
  change kernelSubobject eA ≤ Subobject.mk (Subobject.ofLE B A hBA)
  calc
    kernelSubobject eA = kernelSubobject (eA ≫ imgA.arrow) :=
      (kernelSubobject_comp_mono eA imgA.arrow).symm
    _ = kernelSubobject (A.arrow ≫ p) :=
      congrArg (fun k : (A : C) ⟶ Y => kernelSubobject k) hA
    _ = (Subobject.pullback A.arrow).obj (kernelSubobject p) :=
      (Subobject.pullback_kernelSubobject _ _).symm
    _ ≤ (Subobject.pullback A.arrow).obj B := (Subobject.existsPullbackAdj A.arrow).gc.monotone_u hk
    _ = Subobject.mk (Subobject.ofLE B A hBA) := pullback_obj_ofLE A B hBA

include hk in
/-- The native quotient by the original smaller subobject identifies with the
quotient of its actual image, when the same fixed map's kernel is contained there. -/
def subobjectQuotientImageIso :
    cokernel (Subobject.ofLE B A hBA) ≅
      cokernel (Subobject.ofLE ((Subobject.«exists» p).obj B)
        ((Subobject.«exists» p).obj A) ((Subobject.existsPullbackAdj p).gc.monotone_l hBA)) := by
  let imgA : Subobject Y := (Subobject.«exists» p).obj A
  let imgB : Subobject Y := (Subobject.«exists» p).obj B
  let eA : (A : C) ⟶ (imgA : C) := (Subobject.imageFactorisation p A).F.e
  let eB : (B : C) ⟶ (imgB : C) := (Subobject.imageFactorisation p B).F.e
  letI : Epi eA := imageFactorisation_projection_epi p A
  letI : Epi eB := imageFactorisation_projection_epi p B
  have hImg : imgB ≤ imgA := (Subobject.existsPullbackAdj p).gc.monotone_l hBA
  exact Abelian.cokernelComparisonIsoOfEpi
    (Subobject.ofLE B A hBA) (Subobject.ofLE imgB imgA hImg) eB eA
    (subobjectQuotientImageSquare p B A hBA)
    (subobjectQuotientImageKernel_le p B A hBA hk)

/-- The comparison of quotients commutes with the quotient projections and the projection to the
image. -/
@[reassoc (attr := simp)]
theorem subobjectQuotientImageIso_projection :
    cokernel.π (Subobject.ofLE B A hBA) ≫ (subobjectQuotientImageIso p B A hBA hk).hom =
      (Subobject.imageFactorisation p A).F.e ≫ cokernel.π
        (Subobject.ofLE ((Subobject.«exists» p).obj B) ((Subobject.«exists» p).obj A)
          ((Subobject.existsPullbackAdj p).gc.monotone_l hBA)) :=
  cokernel.π_desc _ _ _

end CategoryTheory.Subobject
