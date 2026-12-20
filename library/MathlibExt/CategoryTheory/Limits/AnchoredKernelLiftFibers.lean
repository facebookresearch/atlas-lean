/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Tactic.Abel

/-!
# Anchored categorical fibers of a morphism

For an actual lift of a map through a morphism, differences identify the entire lift
fiber with maps into the kernel. Changing the test object or a commuting arrow square
transports these coordinates. Changing the anchor is translation by its kernel difference.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u

namespace CategoryTheory.Limits

open CategoryTheory

variable {D : Type u} [Category.{v} D] [Preadditive D]
  {U V : D} (B : U ⟶ V) [HasKernel B] (P : D)

/-- An actual anchor translates the complete lift fiber into the native kernel Hom space. -/
def anchoredKernelLiftFiberEquiv (y : P ⟶ V) (z₀ : P ⟶ U) (hz₀ : z₀ ≫ B = y) :
    { z : P ⟶ U // z ≫ B = y } ≃ (P ⟶ kernel B) where
  toFun z := kernel.lift B (z.val - z₀) (by
    rw [Preadditive.sub_comp, z.property, hz₀, sub_self])
  invFun k := ⟨z₀ + k ≫ kernel.ι B, by
    rw [Preadditive.add_comp, Category.assoc, kernel.condition, comp_zero, hz₀, add_zero]⟩
  left_inv z := by
    apply Subtype.ext
    dsimp only
    rw [kernel.lift_ι]
    abel
  right_inv k := by
    apply (cancel_mono (kernel.ι B)).1
    dsimp only
    rw [kernel.lift_ι]
    abel

/-- The kernel coordinate retains precisely the difference from the actual anchor. -/
@[reassoc]
theorem anchoredKernelLiftFiberEquiv_ι (y : P ⟶ V) (z₀ : P ⟶ U) (hz₀ : z₀ ≫ B = y)
    (z : { z : P ⟶ U // z ≫ B = y }) :
    anchoredKernelLiftFiberEquiv B P y z₀ hz₀ z ≫ kernel.ι B = z.val - z₀ :=
  kernel.lift_ι _ _ _

/-- The inverse coordinate adds the kernel correction to the same actual anchor. -/
theorem anchoredKernelLiftFiberEquiv_symm_val (y : P ⟶ V) (z₀ : P ⟶ U)
    (hz₀ : z₀ ≫ B = y) (k : P ⟶ kernel B) :
    ((anchoredKernelLiftFiberEquiv B P y z₀ hz₀).symm k).val = z₀ + k ≫ kernel.ι B := rfl

/-- Test-object precomposition commutes with the anchored kernel coordinate. -/
theorem anchoredKernelLiftFiberEquiv_precomp {Q : D} (f : Q ⟶ P)
    (y : P ⟶ V) (z₀ : P ⟶ U) (hz₀ : z₀ ≫ B = y)
    (z : { z : P ⟶ U // z ≫ B = y }) :
    anchoredKernelLiftFiberEquiv B Q (f ≫ y) (f ≫ z₀)
        (by rw [Category.assoc, hz₀]) ⟨f ≫ z.val, by rw [Category.assoc, z.property]⟩ =
      f ≫ anchoredKernelLiftFiberEquiv B P y z₀ hz₀ z := by
  apply (cancel_mono (kernel.ι B)).1
  rw [Category.assoc, anchoredKernelLiftFiberEquiv_ι, anchoredKernelLiftFiberEquiv_ι]
  exact (Preadditive.comp_sub f z.val z₀).symm

/-- A new actual anchor translates every old kernel coordinate by its own kernel difference. -/
theorem anchoredKernelLiftFiberEquiv_change_anchor (y : P ⟶ V)
    (z₀ z₁ : P ⟶ U) (hz₀ : z₀ ≫ B = y) (hz₁ : z₁ ≫ B = y)
    (z : { z : P ⟶ U // z ≫ B = y }) :
    anchoredKernelLiftFiberEquiv B P y z₁ hz₁ z =
      anchoredKernelLiftFiberEquiv B P y z₀ hz₀ z -
        anchoredKernelLiftFiberEquiv B P y z₀ hz₀ ⟨z₁, hz₁⟩ := by
  apply (cancel_mono (kernel.ι B)).1
  rw [Preadditive.sub_comp, anchoredKernelLiftFiberEquiv_ι,
    anchoredKernelLiftFiberEquiv_ι, anchoredKernelLiftFiberEquiv_ι]
  abel

variable {U' V' : D} (B' : U' ⟶ V') [HasKernel B'] (φ : Arrow.mk B ⟶ Arrow.mk B')

/-- A genuine commuting arrow square transports every lift to its original target map. -/
def anchoredKernelLiftFiberMap (y : P ⟶ V) :
    { z : P ⟶ U // z ≫ B = y } →
      { z : P ⟶ U' // z ≫ B' = y ≫ φ.right } := fun z =>
  ⟨z.val ≫ φ.left, by rw [Category.assoc, φ.w, ← Category.assoc, z.property]⟩

/-- The same arrow square transports the actual anchor. -/
theorem anchoredKernelLiftFiberMap_anchor (y : P ⟶ V) (z₀ : P ⟶ U)
    (hz₀ : z₀ ≫ B = y) : (z₀ ≫ φ.left) ≫ B' = y ≫ φ.right := by
  rw [Category.assoc, φ.w, ← Category.assoc, hz₀]

/-- Transported fiber coordinates follow the native map between the two kernel objects. -/
theorem anchoredKernelLiftFiberMap_coordinate (y : P ⟶ V) (z₀ : P ⟶ U)
    (hz₀ : z₀ ≫ B = y) (z : { z : P ⟶ U // z ≫ B = y }) :
    anchoredKernelLiftFiberEquiv B' P (y ≫ φ.right) (z₀ ≫ φ.left)
        (anchoredKernelLiftFiberMap_anchor B P B' φ y z₀ hz₀)
        (anchoredKernelLiftFiberMap B P B' φ y z) =
      anchoredKernelLiftFiberEquiv B P y z₀ hz₀ z ≫
        kernel.map B B' φ.left φ.right φ.w.symm := by
  apply (cancel_mono (kernel.ι B')).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι,
    anchoredKernelLiftFiberEquiv_ι_assoc, anchoredKernelLiftFiberEquiv_ι]
  change z.val ≫ φ.left - z₀ ≫ φ.left = (z.val - z₀) ≫ φ.left
  exact (Preadditive.sub_comp z.val z₀ φ.left).symm

end CategoryTheory.Limits
