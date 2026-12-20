/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.AnchoredKernelLiftFibers

/-!
# Lift fibers under actual arrow isomorphisms

An isomorphism of arrows transports an entire categorical lift fiber through its
source and target component isomorphisms. With an actual anchor, the transported kernel
coordinate is its original coordinate followed by the native kernel map of the square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.Limits

open CategoryTheory

variable {D : Type u} [Category.{v} D]
  {U V U' V' : D} {B : U ⟶ V} {B' : U' ⟶ V'}
  (e : Arrow.mk B ≅ Arrow.mk B') (P : D)

local notation "l" => (Arrow.leftFunc : Arrow D ⥤ D).mapIso e
local notation "r" => (Arrow.rightFunc : Arrow D ⥤ D).mapIso e

/-- The actual source and target arrow charts give a bijection of complete lift fibers. -/
def arrowIsoLiftFiberEquiv (y : P ⟶ V) :
    { z : P ⟶ U // z ≫ B = y } ≃ { z : P ⟶ U' // z ≫ B' = y ≫ r.hom } where
  toFun z := ⟨z.val ≫ l.hom, by
    change (z.val ≫ e.hom.left) ≫ B' = y ≫ e.hom.right
    rw [Category.assoc, e.hom.w, ← Category.assoc, z.property]⟩
  invFun z := ⟨z.val ≫ l.inv, by
    change (z.val ≫ e.inv.left) ≫ B = y
    rw [Category.assoc, e.inv.w, ← Category.assoc, z.property, Category.assoc,
      r.hom_inv_id, Category.comp_id]⟩
  left_inv z := by
    apply Subtype.ext
    change (z.val ≫ l.hom) ≫ l.inv = z.val
    rw [Category.assoc, l.hom_inv_id, Category.comp_id]
  right_inv z := by
    apply Subtype.ext
    change (z.val ≫ l.inv) ≫ l.hom = z.val
    rw [Category.assoc, l.inv_hom_id, Category.comp_id]

/-- The forward fiber equivalence uses precisely the original source chart. -/
theorem arrowIsoLiftFiberEquiv_val (y : P ⟶ V) (z : { z : P ⟶ U // z ≫ B = y }) :
    (arrowIsoLiftFiberEquiv e P y z).val = z.val ≫ e.hom.left := rfl

/-- The inverse fiber equivalence uses precisely the original inverse source chart. -/
theorem arrowIsoLiftFiberEquiv_symm_val (y : P ⟶ V)
    (z : { z : P ⟶ U' // z ≫ B' = y ≫ e.hom.right }) :
    ((arrowIsoLiftFiberEquiv e P y).symm z).val = z.val ≫ e.inv.left := rfl

variable [Preadditive D] [HasKernel B] [HasKernel B']

/-- The anchor is transported by the same original source chart. -/
theorem arrowIsoLiftFiber_anchor (y : P ⟶ V) (z₀ : P ⟶ U) (hz₀ : z₀ ≫ B = y) :
    (z₀ ≫ e.hom.left) ≫ B' = y ≫ e.hom.right :=
  anchoredKernelLiftFiberMap_anchor B P B' e.hom y z₀ hz₀

/-- The actual arrow-isomorphism square transports the native anchored kernel coordinate. -/
theorem arrowIsoLiftFiber_coordinate (y : P ⟶ V) (z₀ : P ⟶ U) (hz₀ : z₀ ≫ B = y)
    (z : { z : P ⟶ U // z ≫ B = y }) :
    anchoredKernelLiftFiberEquiv B' P (y ≫ e.hom.right) (z₀ ≫ e.hom.left)
        (arrowIsoLiftFiber_anchor e P y z₀ hz₀) (arrowIsoLiftFiberEquiv e P y z) =
      anchoredKernelLiftFiberEquiv B P y z₀ hz₀ z ≫
        kernel.map B B' e.hom.left e.hom.right e.hom.w.symm :=
  anchoredKernelLiftFiberMap_coordinate B P B' e.hom y z₀ hz₀ z

end CategoryTheory.Limits
