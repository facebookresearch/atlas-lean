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

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits

/-!
# The quotient of the images of nested subobjects

For nested subobjects B ≤ Z, a morphism whose kernel lies in B induces an
isomorphism from Z/B to the quotient of their images. The isomorphism
uses the chosen cokernels and commutes with their projection maps.
-/

public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Subobject

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (f : X ⟶ Y) {B Z : Subobject X} (h : B ≤ Z)

/-- The canonical inclusion of the images of nested subobjects. -/
def imageOfLE : (imageSubobject (B.arrow ≫ f) : C) ⟶ (imageSubobject (Z.arrow ≫ f) : C) :=
  Subobject.ofLE _ _ (by
    let i := Subobject.ofLE B Z h
    have hi : i ≫ (Z.arrow ≫ f) = B.arrow ≫ f :=
      (Category.assoc i Z.arrow f).symm.trans
        (congrArg (fun t : (B : C) ⟶ X => t ≫ f) (Subobject.ofLE_arrow h))
    exact hi ▸ imageSubobject_comp_le i (Z.arrow ≫ f))

/-- The inclusion of the two images has the original arrows into the target. -/
@[reassoc]
theorem imageOfLE_arrow :
    imageOfLE f h ≫ (imageSubobject (Z.arrow ≫ f)).arrow =
      (imageSubobject (B.arrow ≫ f)).arrow := by
  unfold imageOfLE
  exact Subobject.ofLE_arrow _

private def quotientImageIsoData (hk : kernelSubobject f ≤ B) :
    { e : cokernel (Subobject.ofLE B Z h) ≅ cokernel (imageOfLE f h) //
      cokernel.π (Subobject.ofLE B Z h) ≫ e.hom =
        factorThruImageSubobject (Z.arrow ≫ f) ≫ cokernel.π (imageOfLE f h) } := by
  let Z' := imageSubobject (Z.arrow ≫ f)
  let B' := imageSubobject (B.arrow ≫ f)
  let i := Subobject.ofLE B Z h
  let j := imageOfLE f h
  let eZ : (Z : C) ⟶ (Z' : C) := factorThruImageSubobject (Z.arrow ≫ f)
  let eB : (B : C) ⟶ (B' : C) := factorThruImageSubobject (B.arrow ≫ f)
  let _ : Epi eZ := inferInstanceAs (Epi (factorThruImageSubobject (Z.arrow ≫ f)))
  let _ : Epi eB := inferInstanceAs (Epi (factorThruImageSubobject (B.arrow ≫ f)))
  have hZ : eZ ≫ Z'.arrow = Z.arrow ≫ f := imageSubobject_arrow_comp _
  have hB : eB ≫ B'.arrow = B.arrow ≫ f := imageSubobject_arrow_comp _
  have hj : j ≫ Z'.arrow = B'.arrow := imageOfLE_arrow f h
  have hi : i ≫ Z.arrow = B.arrow := Subobject.ofLE_arrow h
  have hcomm : i ≫ eZ = eB ≫ j := (cancel_mono Z'.arrow).1 (by
    calc
      (i ≫ eZ) ≫ Z'.arrow = i ≫ (eZ ≫ Z'.arrow) := Category.assoc i eZ Z'.arrow
      _ = i ≫ Z.arrow ≫ f := congrArg (fun g : (Z : C) ⟶ Y => i ≫ g) hZ
      _ = B.arrow ≫ f := (Category.assoc i Z.arrow f).symm.trans
        (congrArg (fun g : (B : C) ⟶ X => g ≫ f) hi)
      _ = eB ≫ B'.arrow := hB.symm
      _ = (eB ≫ j) ≫ Z'.arrow :=
        ((Category.assoc eB j Z'.arrow).trans (congrArg (fun g => eB ≫ g) hj)).symm)
  let k := kernel.ι eZ
  have hkf : (k ≫ Z.arrow) ≫ f = 0 :=
    (Category.assoc k Z.arrow f).trans
      ((congrArg (fun g : (Z : C) ⟶ Y => k ≫ g) hZ.symm).trans
        ((Category.assoc k eZ Z'.arrow).symm.trans
          ((congrArg (fun g : kernel eZ ⟶ (Z' : C) => g ≫ Z'.arrow)
            (kernel.condition eZ)).trans zero_comp)))
  let t := factorThruKernelSubobject f (k ≫ Z.arrow) hkf
  let v := Subobject.ofLE (kernelSubobject f) B hk
  have hv : v ≫ B.arrow = (kernelSubobject f).arrow := Subobject.ofLE_arrow hk
  have ht : t ≫ (kernelSubobject f).arrow = k ≫ Z.arrow :=
    factorThruKernelSubobject_comp_arrow f (k ≫ Z.arrow) hkf
  have hki : (t ≫ v) ≫ i = k := (cancel_mono Z.arrow).1 (by
    calc
      ((t ≫ v) ≫ i) ≫ Z.arrow = (t ≫ v) ≫ (i ≫ Z.arrow) :=
        Category.assoc (t ≫ v) i Z.arrow
      _ = (t ≫ v) ≫ B.arrow := congrArg (fun g => (t ≫ v) ≫ g) hi
      _ = t ≫ (v ≫ B.arrow) := Category.assoc t v B.arrow
      _ = t ≫ (kernelSubobject f).arrow := congrArg (fun g => t ≫ g) hv
      _ = k ≫ Z.arrow := ht)
  let q := cokernel.π j
  let b : (Z : C) ⟶ cokernel j := eZ ≫ q
  let _ : Epi b := inferInstanceAs (Epi (eZ ≫ q))
  have hb : i ≫ b = 0 :=
    (Category.assoc i eZ q).symm.trans
      ((congrArg (fun g : (B : C) ⟶ (Z' : C) => g ≫ q) hcomm).trans
        ((Category.assoc eB j q).trans
          ((congrArg (fun g => eB ≫ g) (cokernel.condition j)).trans comp_zero)))
  let H : IsColimit (CokernelCofork.ofπ b hb) :=
    CokernelCofork.IsColimit.ofπ' b hb (fun {T} g hg => by
      have hgk : k ≫ g = 0 :=
        (congrArg (fun s => s ≫ g) hki.symm).trans
          ((Category.assoc (t ≫ v) i g).trans
            ((congrArg (fun s => (t ≫ v) ≫ s) hg).trans comp_zero))
      let g' : (Z' : C) ⟶ T := Abelian.epiDesc eZ g hgk
      have hg' : eZ ≫ g' = g := Abelian.comp_epiDesc eZ g hgk
      have hgj : j ≫ g' = 0 := (cancel_epi eB).1
        ((Category.assoc eB j g').symm.trans
          ((congrArg (fun s : (B : C) ⟶ (Z' : C) => s ≫ g') hcomm.symm).trans
            ((Category.assoc i eZ g').trans
              ((congrArg (fun s : (Z : C) ⟶ T => i ≫ s) hg').trans
                (hg.trans comp_zero.symm)))))
      let l := cokernel.desc j g' hgj
      have hl : q ≫ l = g' := cokernel.π_desc _ _ _
      exact ⟨l, (Category.assoc eZ q l).trans ((congrArg (fun a => eZ ≫ a) hl).trans hg')⟩)
  let e : cokernel i ≅ cokernel j := (cokernelIsCokernel i).coconePointUniqueUpToIso H
  have he : cokernel.π i ≫ e.hom = b :=
    (cokernelIsCokernel i).comp_coconePointUniqueUpToIso_hom H WalkingParallelPair.one
  exact ⟨e, he⟩

/-- If the kernel lies in the smaller subobject, quotienting the two images gives
the original quotient. -/
def quotientImageIsoOfKernelLe (hk : kernelSubobject f ≤ B) :
    cokernel (Subobject.ofLE B Z h) ≅ cokernel (imageOfLE f h) :=
  (quotientImageIsoData f h hk).1

/-- The quotient isomorphism is induced by the actual factor through the image of
the larger subobject. -/
@[reassoc]
theorem quotientImageIsoOfKernelLe_fac (hk : kernelSubobject f ≤ B) :
    cokernel.π (Subobject.ofLE B Z h) ≫ (quotientImageIsoOfKernelLe f h hk).hom =
      factorThruImageSubobject (Z.arrow ≫ f) ≫ cokernel.π (imageOfLE f h) :=
  (quotientImageIsoData f h hk).2

end CategoryTheory.Subobject
