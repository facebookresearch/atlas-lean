/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.SubobjectQuotientImageComparison
public import MathlibExt.CategoryTheory.Abelian.SubobjectQuotientPullbackComparison

/-!
# Inverse maps of subobject quotient comparisons

Precomposing the inverse pullback quotient comparison with its cokernel
projection gives the inverse pullback projection followed by the restricted
quotient projection. For an isomorphism of ambient objects, the image
comparison has the corresponding formula using the inverse image projection.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Image projection through an actual isomorphism is an isomorphism on each original subobject. -/
instance imageFactorisation_projection_isIso {X Y : C} (p : X ⟶ Y) [IsIso p]
    (A : Subobject X) : IsIso ((Subobject.imageFactorisation p A).F.e) := by
  letI := imageFactorisation_projection_epi p A
  letI : Mono ((Subobject.imageFactorisation p A).F.e) :=
    mono_of_mono_fac (imageFactorisation_projection_arrow p A)
  exact isIso_of_mono_of_epi _

/-- The inverse quotient comparison under native contained-subobject pullback
has the original inverse pullback projection as its cycle component. -/
@[reassoc (attr := simp)]
theorem subobjectQuotientPullbackIso_inv_projection {X : C}
    (Y A B : Subobject X) (hBA : B ≤ A) (hAY : A ≤ Y) :
    cokernel.π (Subobject.ofLE B A hBA) ≫
        (subobjectQuotientPullbackIso Y A B hBA hAY).inv =
      (pullbackContainedIso Y A hAY).inv ≫
        cokernel.π (Subobject.ofLE
          ((Subobject.pullback Y.arrow).obj B) ((Subobject.pullback Y.arrow).obj A)
          ((Subobject.existsPullbackAdj Y.arrow).gc.monotone_u hBA)) :=
  cokernel.π_desc _ _ _

end CategoryTheory.Subobject

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {A B B' : C} (a : A ⟶ B) [Mono a] (p : B ⟶ B') [IsIso p]
  (hk : kernelSubobject p ≤ Subobject.mk a)

/-- Descent of the original quotient through an actual isomorphism is inverse transport. -/
theorem cokernelComparisonCoverDesc_of_isIso :
    cokernelComparisonCoverDesc a p hk = inv p ≫ cokernel.π a := by
  apply (cancel_epi p).1
  rw [cokernelComparisonCoverDesc_projection, ← Category.assoc,
    IsIso.hom_inv_id, Category.id_comp]

end CategoryTheory.Abelian

namespace CategoryTheory.Subobject

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y : C} (p : X ⟶ Y) [IsIso p]
  (B A : Subobject X) (hBA : B ≤ A) (hk : kernelSubobject p ≤ B)

/-- The inverse native image-quotient comparison through an isomorphism is
the inverse actual image projection followed by the original quotient projection. -/
@[reassoc (attr := simp)]
theorem subobjectQuotientImageIso_inv_projection :
    cokernel.π (Subobject.ofLE ((Subobject.«exists» p).obj B) ((Subobject.«exists» p).obj A)
        ((Subobject.existsPullbackAdj p).gc.monotone_l hBA)) ≫
      (subobjectQuotientImageIso p B A hBA hk).inv =
        inv ((Subobject.imageFactorisation p A).F.e) ≫ cokernel.π (Subobject.ofLE B A hBA) := by
  let imgA : Subobject Y := (Subobject.«exists» p).obj A
  let imgB : Subobject Y := (Subobject.«exists» p).obj B
  let eA : (A : C) ⟶ (imgA : C) := (Subobject.imageFactorisation p A).F.e
  let eB : (B : C) ⟶ (imgB : C) := (Subobject.imageFactorisation p B).F.e
  have hImg : imgB ≤ imgA := (Subobject.existsPullbackAdj p).gc.monotone_l hBA
  let inc : (B : C) ⟶ (A : C) := Subobject.ofLE B A hBA
  let imgInc : (imgB : C) ⟶ (imgA : C) := Subobject.ofLE imgB imgA hImg
  letI : Mono inc := inferInstanceAs (Mono (Subobject.ofLE B A hBA))
  letI : Mono imgInc := inferInstanceAs (Mono (Subobject.ofLE imgB imgA hImg))
  letI : Epi eA := imageFactorisation_projection_epi p A
  letI : Epi eB := imageFactorisation_projection_epi p B
  letI : IsIso eA := imageFactorisation_projection_isIso p A
  have hSquare : inc ≫ eA = eB ≫ imgInc := subobjectQuotientImageSquare p B A hBA
  have hKernel : kernelSubobject eA ≤ Subobject.mk inc :=
    subobjectQuotientImageKernel_le p B A hBA hk
  change cokernel.π imgInc ≫ Abelian.cokernelComparisonInverse inc imgInc eB eA hSquare hKernel =
    inv eA ≫ cokernel.π inc
  exact (Abelian.cokernelComparisonInverse_projection inc imgInc eB eA hSquare hKernel).trans
    (Abelian.cokernelComparisonCoverDesc_of_isIso inc eA hKernel)

end CategoryTheory.Subobject
