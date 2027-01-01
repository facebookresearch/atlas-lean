/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.Algebra.Category.Grp.Subobject
import MathlibExt.CategoryTheory.Abelian.DiagramLemmas.KernelProductDetection

/-!
# Two probes miss a nonzero component of an image

Map `(x,y)` to `(x,x,y)` in the product of three integer groups. The
first two projections both erase the image of `(0,1)`. Their joint
kernel therefore differs from the kernel of the original map.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.KernelProductDetection

private abbrev source : AddCommGrpCat.{0} := AddCommGrpCat.of (ℤ × ℤ)
private abbrev target : AddCommGrpCat.{0} := AddCommGrpCat.of (ℤ × ℤ × ℤ)
private abbrev Z : AddCommGrpCat.{0} := AddCommGrpCat.of ℤ

private def diagonal : source ⟶ target :=
  AddCommGrpCat.ofHom
    { toFun := fun a => (a.1, a.1, a.2)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

private def probe : Bool → (target ⟶ Z)
  | false => AddCommGrpCat.ofHom (AddMonoidHom.fst ℤ (ℤ × ℤ))
  | true => AddCommGrpCat.ofHom ((AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ)))

private def witness : Z ⟶ source :=
  AddCommGrpCat.ofHom
    { toFun := fun n => (0, n)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

local instance : LocallySmall.{0} AddCommGrpCat.{0} := inferInstance

example :
    (⨅ j : Bool, kernelSubobject (diagonal ≫ probe j)) ≠ kernelSubobject diagonal := by
  intro same
  let probeProduct := Pi.lift (f := fun _ : Bool => Z) probe
  have hker : kernelSubobject (diagonal ≫ probeProduct) = kernelSubobject diagonal :=
    (iInf_kernelSubobject_comp_piLift.{1, 0, 0, 0}
      (Y := fun _ : Bool => Z) diagonal probe).symm.trans same
  letI : Mono (image.ι diagonal ≫ probeProduct) :=
    (mono_image_ι_comp_iff_kernelSubobject_comp_eq diagonal probeProduct).mpr hker
  have hzero : witness ≫ (diagonal ≫ probeProduct) = 0 := by
    apply Pi.hom_ext
    intro j
    simp only [probeProduct, Category.assoc, Pi.lift_comp_π, zero_comp]
    cases j <;> ext n <;> rfl
  have hImage : witness ≫ factorThruImage diagonal = 0 := by
    apply zero_of_comp_mono (image.ι diagonal ≫ probeProduct)
    calc
      _ = witness ≫ ((factorThruImage diagonal ≫ image.ι diagonal) ≫ probeProduct) := by
        simp only [Category.assoc]
      _ = _ := by rw [image.fac, hzero]
  have hLost : witness ≫ diagonal = 0 := by
    calc
      _ = (witness ≫ factorThruImage diagonal) ≫ image.ι diagonal := by
        rw [Category.assoc, image.fac]
      _ = _ := by rw [hImage, zero_comp]
  have atOne := ConcreteCategory.congr_hom hLost (1 : ℤ)
  change ((0 : ℤ), (0 : ℤ), (1 : ℤ)) = ((0 : ℤ), (0 : ℤ), (0 : ℤ)) at atOne
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (congrArg (fun a : ℤ × ℤ × ℤ => a.2.2) atOne)

end MathlibExtTest.KernelProductDetection
