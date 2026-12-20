/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryHomologyCharts
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic
public import Mathlib.CategoryTheory.HomCongr
public import MathlibExt.CategoryTheory.Limits.AnchoredKernelLiftFibers
public import Mathlib.Tactic.Abel

/-!
# Categorical lift fibers and projective boundary obstructions

An anchored fiber of maps through the transported boundary is a translate of the Hom
space into its kernel, hence of the Hom space into first mapped homology. Projectivity
of the test object makes vanishing of the second mapped homology obstruction sufficient
for a lift. The construction uses the native epic kernel lift of the cokernel row.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ComposableArrows C 3} (hS : S.Exact) (H : C ⥤ D) [H.Additive]
  (P : D)

local notation "B" => hS.fourTermBoundaryTransport H
local notation "U" => cokernel (H.map (S.map' 0 1))
local notation "V" => kernel (H.map (S.map' 2 3))
local notation "H₁" => ((hS.sc' 0 1 2).map H).homology
local notation "H₂" => ((hS.sc' 1 2 3).map H).homology

/-- The boundary lift fiber uses the shared anchored native kernel coordinate. -/
def categoricalBoundaryLiftFiberEquivKernel (y : P ⟶ V) (z₀ : P ⟶ U)
    (hz₀ : z₀ ≫ B = y) : { z : P ⟶ U // z ≫ B = y } ≃ (P ⟶ kernel B) :=
  anchoredKernelLiftFiberEquiv B P y z₀ hz₀

/-- The categorical lift parameter records exactly the difference from its chosen anchor. -/
@[reassoc]
theorem categoricalBoundaryLiftFiberEquivKernel_ι (y : P ⟶ V) (z₀ : P ⟶ U)
    (hz₀ : z₀ ≫ B = y) (z : { z : P ⟶ U // z ≫ B = y }) :
    hS.categoricalBoundaryLiftFiberEquivKernel H P y z₀ hz₀ z ≫ kernel.ι B = z.val - z₀ :=
  kernel.lift_ι _ _ _

/-- First mapped homology parametrizes all categorical lifts with a specified actual anchor. -/
def categoricalBoundaryLiftFiberEquivHomology (y : P ⟶ V) (z₀ : P ⟶ U)
    (hz₀ : z₀ ≫ B = y) : { z : P ⟶ U // z ≫ B = y } ≃ (P ⟶ H₁) :=
  (hS.categoricalBoundaryLiftFiberEquivKernel H P y z₀ hz₀).trans
    (Iso.homCongr (Iso.refl P) (hS.firstMappedHomologyKernelIso H).symm)

/-- Changing the test object commutes with the kernel coordinate of every anchored lift. -/
theorem categoricalBoundaryLiftFiberEquivKernel_precomp {Q : D} (f : Q ⟶ P)
    (y : P ⟶ V) (z₀ : P ⟶ U) (hz₀ : z₀ ≫ B = y)
    (z : { z : P ⟶ U // z ≫ B = y }) :
    hS.categoricalBoundaryLiftFiberEquivKernel H Q (f ≫ y) (f ≫ z₀)
        (by rw [Category.assoc, hz₀]) ⟨f ≫ z.val, by rw [Category.assoc, z.property]⟩ =
      f ≫ hS.categoricalBoundaryLiftFiberEquivKernel H P y z₀ hz₀ z := by
  exact anchoredKernelLiftFiberEquiv_precomp B P f y z₀ hz₀ z

variable [Projective P]

/-- Native projectivity lifts a map with zero actual cokernel obstruction through the boundary. -/
def projectiveBoundaryLift (y : P ⟶ V) (hy : y ≫ cokernel.π B = 0) : P ⟶ U := by
  let l := kernel.lift (cokernel.π B) B (cokernel.condition B)
  let r := kernel.lift (cokernel.π B) y hy
  letI : Epi l := (ShortComplex.cokernelSequence_exact B).epi_kernelLift
  exact Projective.factorThru r l

/-- The constructed projective lift has the prescribed original boundary value. -/
@[reassoc]
theorem projectiveBoundaryLift_comp (y : P ⟶ V) (hy : y ≫ cokernel.π B = 0) :
    hS.projectiveBoundaryLift H P y hy ≫ B = y := by
  let l := kernel.lift (cokernel.π B) B (cokernel.condition B)
  let r := kernel.lift (cokernel.π B) y hy
  letI : Epi l := (ShortComplex.cokernelSequence_exact B).epi_kernelLift
  change Projective.factorThru r l ≫ B = y
  calc
    _ = Projective.factorThru r l ≫ l ≫ kernel.ι (cokernel.π B) := by
      rw [kernel.lift_ι]
    _ = r ≫ kernel.ι (cokernel.π B) := by
      rw [← Category.assoc, Projective.factorThru_comp]
    _ = y := kernel.lift_ι _ _ _

/-- For a projective test object, the actual cokernel obstruction characterizes liftability. -/
theorem projectiveBoundaryLift_exists_iff (y : P ⟶ V) :
    (∃ z : P ⟶ U, z ≫ B = y) ↔ y ≫ cokernel.π B = 0 := by
  constructor
  · rintro ⟨z, rfl⟩
    rw [Category.assoc, cokernel.condition, comp_zero]
  · intro hy
    exact ⟨hS.projectiveBoundaryLift H P y hy, hS.projectiveBoundaryLift_comp H P y hy⟩

/-- Second mapped homology is the complete Hom obstruction for a projective test object. -/
theorem projectiveBoundaryHomology_obstruction_iff (y : P ⟶ V) :
    (∃ z : P ⟶ U, z ≫ B = y) ↔
      y ≫ cokernel.π B ≫ (hS.secondMappedHomologyCokernelIso H).inv = 0 := by
  rw [hS.projectiveBoundaryLift_exists_iff H P y]
  constructor
  · intro hy
    rw [← Category.assoc, hy, zero_comp]
  · intro hy
    apply (cancel_mono (hS.secondMappedHomologyCokernelIso H).inv).1
    simpa only [Category.assoc, zero_comp] using hy

end CategoryTheory.ComposableArrows.Exact
