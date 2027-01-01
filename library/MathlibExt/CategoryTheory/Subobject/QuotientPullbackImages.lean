/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.CategoryTheory.Subobject.QuotientImage

/-!
# Quotients of images after pullback to a subobject

Nested subobjects inside a monomorphism can be pulled back to its source
before taking a quotient. A second map then identifies the quotient with the
quotient of the images whenever its kernel lies in the smaller pullback.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Subobject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private def imageOfLEQuotientIsoOfEq {X Y : C} (f : X ⟶ Y) {B Z : Subobject X}
    (h : B ≤ Z) {B' Z' : Subobject Y} (h' : B' ≤ Z')
    (hb : (Subobject.«exists» f).obj B = B') (hz : (Subobject.«exists» f).obj Z = Z') :
    cokernel (Subobject.imageOfLE f h) ≅ cokernel (Subobject.ofLE B' Z' h') := by
  have hB : imageSubobject (B.arrow ≫ f) = B' := (Subobject.exists_eq_imageSubobject f B).symm.trans hb
  have hZ : imageSubobject (Z.arrow ≫ f) = Z' := (Subobject.exists_eq_imageSubobject f Z).symm.trans hz
  clear hb hz
  subst B'
  subst Z'
  have hmap : Subobject.imageOfLE f h =
      Subobject.ofLE (imageSubobject (B.arrow ≫ f)) (imageSubobject (Z.arrow ≫ f)) h' :=
    (cancel_mono (imageSubobject (Z.arrow ≫ f)).arrow).1
      ((Subobject.imageOfLE_arrow f h).trans (Subobject.ofLE_arrow h').symm)
  exact cokernelIsoOfEq hmap

/-- If a monomorphism contains the two subobjects and the kernel of the second map
lies in the pullback of the smaller subobject, the quotient agrees with the
quotient of the two images of the pullbacks. -/
def quotientPullbackImagesIso {H X Y : C} (i : H ⟶ X) [Mono i] (q : H ⟶ Y)
    {B Z : Subobject X} (h : B ≤ Z) (hZ : Z ≤ Subobject.mk i)
    (hk : kernelSubobject q ≤ (Subobject.pullback i).obj B)
    {B' Z' : Subobject Y} (h' : B' ≤ Z')
    (hb : (Subobject.«exists» q).obj ((Subobject.pullback i).obj B) = B')
    (hz : (Subobject.«exists» q).obj ((Subobject.pullback i).obj Z) = Z') :
    cokernel (Subobject.ofLE B Z h) ≅ cokernel (Subobject.ofLE B' Z' h') := by
  let A := (Subobject.pullback i).obj B
  let S := (Subobject.pullback i).obj Z
  have ha : A ≤ S := (Subobject.pullback i).monotone h
  have hB : (Subobject.«exists» i).obj A = B :=
    (Subobject.exists_pullback_eq_inf_of_mono i B).trans (inf_eq_left.mpr (h.trans hZ))
  have hS : (Subobject.«exists» i).obj S = Z :=
    (Subobject.exists_pullback_eq_inf_of_mono i Z).trans (inf_eq_left.mpr hZ)
  have hi : kernelSubobject i ≤ A := by
    let z : kernel i ⟶ (A : C) := 0
    have hz' : z ≫ A.arrow = kernel.ι i :=
      zero_comp.trans ((isZero_kernel_of_mono i).eq_of_src (kernel.ι i) 0).symm
    exact (Subobject.mk_le_mk_of_comm z hz').trans (Subobject.mk_arrow A).le
  let e := Subobject.quotientImageIsoOfKernelLe i ha hi ≪≫ imageOfLEQuotientIsoOfEq i ha h hB hS
  let d := Subobject.quotientImageIsoOfKernelLe q ha hk ≪≫ imageOfLEQuotientIsoOfEq q ha h' hb hz
  exact e.symm ≪≫ d

end CategoryTheory.Subobject
