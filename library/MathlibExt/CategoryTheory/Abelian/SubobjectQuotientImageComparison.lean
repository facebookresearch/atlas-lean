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

/-! # Original subobject quotients through a fixed map with controlled kernel -/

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

@[reassoc (attr := simp)]
theorem imageFactorisation_projection_arrow (A : Subobject X) :
    (Subobject.imageFactorisation p A).F.e ≫ ((Subobject.«exists» p).obj A).arrow =
      A.arrow ≫ p := by
  simpa only [Subobject.imageFactorisation_F_m] using (Subobject.imageFactorisation p A).F.fac

variable (B A : Subobject X) (hBA : B ≤ A) (hk : kernelSubobject p ≤ B)

local notation "e" A => (Subobject.imageFactorisation p A).F.e
local notation "hIm" => (Subobject.existsPullbackAdj p).gc.monotone_l hBA

/-- The native image projections preserve the original contained-subobject inclusion. -/
theorem subobjectQuotientImageSquare :
    Subobject.ofLE B A hBA ≫ e A =
      e B ≫ Subobject.ofLE ((Subobject.«exists» p).obj B) ((Subobject.«exists» p).obj A) hIm := by
  apply (cancel_mono ((Subobject.«exists» p).obj A).arrow).1
  simp only [Category.assoc, imageFactorisation_projection_arrow,
    Subobject.ofLE_arrow, Subobject.ofLE_arrow_assoc]

include hk in
/-- The actual restricted image projection has its kernel inside the original
smaller subobject, by the given fixed-map kernel containment. -/
theorem subobjectQuotientImageKernel_le :
    kernelSubobject (e A) ≤ Subobject.mk (Subobject.ofLE B A hBA) := by
  calc
    kernelSubobject (e A) = kernelSubobject (e A ≫ ((Subobject.«exists» p).obj A).arrow) :=
      (kernelSubobject_comp_mono _ _).symm
    _ = kernelSubobject (A.arrow ≫ p) := by rw [imageFactorisation_projection_arrow]
    _ = (Subobject.pullback A.arrow).obj (kernelSubobject p) :=
      (Subobject.pullback_kernelSubobject _ _).symm
    _ ≤ (Subobject.pullback A.arrow).obj B := (Subobject.existsPullbackAdj A.arrow).gc.monotone_u hk
    _ = Subobject.mk (Subobject.ofLE B A hBA) := pullback_obj_ofLE A B hBA

/-- The native quotient by the original smaller subobject identifies with the
quotient of its actual image, when the same fixed map's kernel is contained there. -/
def subobjectQuotientImageIso :
    cokernel (Subobject.ofLE B A hBA) ≅
      cokernel (Subobject.ofLE ((Subobject.«exists» p).obj B)
        ((Subobject.«exists» p).obj A) hIm) := by
  letI := imageFactorisation_projection_epi p B
  letI := imageFactorisation_projection_epi p A
  exact Abelian.cokernelComparisonIsoOfEpi _ _ (e B) (e A)
    (subobjectQuotientImageSquare p B A hBA)
    (subobjectQuotientImageKernel_le p B A hBA hk)

@[reassoc (attr := simp)]
theorem subobjectQuotientImageIso_projection :
    cokernel.π (Subobject.ofLE B A hBA) ≫ (subobjectQuotientImageIso p B A hBA hk).hom =
      e A ≫ cokernel.π
        (Subobject.ofLE ((Subobject.«exists» p).obj B) ((Subobject.«exists» p).obj A) hIm) :=
  cokernel.π_desc _ _ _

end CategoryTheory.Subobject
