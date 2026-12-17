/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authors: @toskua
module

public import MathlibExt.CategoryTheory.Abelian.MonoSubobjectPullbackSup

/-!
# Quotients of pullbacks along a subobject

For nested subobjects `B ≤ A ≤ Y`, the quotient of their restrictions to `Y`
is isomorphic to the cokernel of the inclusion of `B` into `A`. The isomorphism
is induced by the chosen pullback projections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Subobject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}
  (Y A B : Subobject X) (hBA : B ≤ A) (hAY : A ≤ Y)

/-- The native contained-subobject pullback isos preserve the original quotient inclusion. -/
theorem quotientPullbackSquare :
    Subobject.ofLE ((Subobject.pullback Y.arrow).obj B) ((Subobject.pullback Y.arrow).obj A)
        ((Subobject.existsPullbackAdj Y.arrow).gc.monotone_u hBA) ≫ (pullbackContainedIso Y A hAY).hom =
      (pullbackContainedIso Y B (hBA.trans hAY)).hom ≫ Subobject.ofLE B A hBA := by
  apply (cancel_mono A.arrow).1
  simp only [Category.assoc, pullbackContainedIso_arrow, Subobject.ofLE_arrow,
    Subobject.ofLE_arrow_assoc]

/-- Pullback along the original larger-subobject arrow gives the same original quotient,
through the actual native pullback projections of its two contained subobjects. -/
def subobjectQuotientPullbackIso :
    cokernel (Subobject.ofLE
      ((Subobject.pullback Y.arrow).obj B) ((Subobject.pullback Y.arrow).obj A)
      ((Subobject.existsPullbackAdj Y.arrow).gc.monotone_u hBA)) ≅
        cokernel (Subobject.ofLE B A hBA) :=
  cokernel.mapIso _ _ (pullbackContainedIso Y B (hBA.trans hAY))
    (pullbackContainedIso Y A hAY) (quotientPullbackSquare Y A B hBA hAY)

/-- The comparison of quotients commutes with the quotient projections and the identification of the
pullback. -/
@[reassoc (attr := simp)]
theorem subobjectQuotientPullbackIso_projection :
    cokernel.π (Subobject.ofLE
      ((Subobject.pullback Y.arrow).obj B) ((Subobject.pullback Y.arrow).obj A)
      ((Subobject.existsPullbackAdj Y.arrow).gc.monotone_u hBA)) ≫
        (subobjectQuotientPullbackIso Y A B hBA hAY).hom =
      (pullbackContainedIso Y A hAY).hom ≫ cokernel.π (Subobject.ofLE B A hBA) :=
  cokernel.π_desc _ _ _

end CategoryTheory.Subobject
