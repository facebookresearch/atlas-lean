/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# A quotient of an embedded kernel stage

A monomorphism embeds a stage in an ambient object. An epimorphism from that stage
exhibits its target as the quotient by the embedded kernel. Finite changes of stage
and target coordinates preserve the embedded kernel subobject.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace CategoryTheory.Subobject

open Limits

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Z Y : C} (i : Z ⟶ X) [Mono i] (p : Z ⟶ Y)

/-- The embedded kernel of the stage projection lies in the embedded stage. -/
lemma embeddedKernel_le : Subobject.mk (kernel.ι p ≫ i) ≤ Subobject.mk i :=
  Subobject.mk_le_mk_of_comm (kernel.ι p) rfl

/-- The quotient of the embedded kernel is the actual epimorphism target. -/
def embeddedKernelQuotientIso [Epi p] :
    cokernel (Subobject.ofLE (Subobject.mk (kernel.ι p ≫ i)) (Subobject.mk i)
      (embeddedKernel_le i p)) ≅ Y := by
  let eB := Subobject.underlyingIso (kernel.ι p ≫ i)
  let eZ := Subobject.underlyingIso i
  have w : Subobject.ofLE (Subobject.mk (kernel.ι p ≫ i)) (Subobject.mk i)
      (embeddedKernel_le i p) ≫ eZ.hom = eB.hom ≫ kernel.ι p := by
    apply (cancel_mono i).mp
    dsimp only [eB, eZ]
    simp only [Category.assoc, Subobject.underlyingIso_hom_comp_eq_mk,
      Subobject.ofLE_arrow]
  let e := cokernel.mapIso
    (f := Subobject.ofLE (Subobject.mk (kernel.ι p ≫ i)) (Subobject.mk i)
      (embeddedKernel_le i p)) (kernel.ι p) eB eZ w
  let h : IsColimit (CokernelCofork.ofπ p (kernel.condition p)) :=
    Abelian.epiIsCokernelOfKernel (f := p)
      (KernelFork.ofι (kernel.ι p) (kernel.condition p)) (kernelIsKernel p)
  exact e ≪≫ (cokernelIsCokernel (kernel.ι p)).coconePointUniqueUpToIso h

/-- An actual isomorphism square of stage projections preserves its embedded kernel. -/
lemma embeddedKernel_eq_of_arrowIso
    {Z' Y' : C} (i' : Z' ⟶ X) [Mono i'] (p' : Z' ⟶ Y')
    (a : Z ≅ Z') (b : Y ≅ Y')
    (hi : a.hom ≫ i' = i) (hp : p ≫ b.hom = a.hom ≫ p') :
    Subobject.mk (kernel.ι p ≫ i) = Subobject.mk (kernel.ι p' ≫ i') := by
  let e := kernel.mapIso (f := p) p' a b hp
  apply Subobject.mk_eq_mk_of_comm _ _ e
  calc
    e.hom ≫ (kernel.ι p' ≫ i') = (e.hom ≫ kernel.ι p') ≫ i' :=
      (Category.assoc _ _ _).symm
    _ = (kernel.ι p ≫ a.hom) ≫ i' := by
      have hzero : (kernel.ι p ≫ a.hom) ≫ p' = 0 := by
        rw [Category.assoc, ← hp, ← Category.assoc, kernel.condition, zero_comp]
      dsimp only [e, kernel.mapIso]
      change (kernel.lift p' (kernel.ι p ≫ a.hom) hzero ≫ kernel.ι p') ≫ i' =
        (kernel.ι p ≫ a.hom) ≫ i'
      exact congrArg (fun k : kernel p ⟶ Z' => k ≫ i')
        (kernel.lift_ι p' (kernel.ι p ≫ a.hom) hzero)
    _ = kernel.ι p ≫ i := by rw [Category.assoc, hi]

end CategoryTheory.Subobject
