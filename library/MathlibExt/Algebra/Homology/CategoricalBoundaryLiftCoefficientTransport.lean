/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CategoricalFourTermBoundaryLiftFibers

/-!
# Coefficient transport of categorical boundary lift fibers

A natural transformation of additive coefficient functors gives the native quotient and
kernel squares of the transported boundary. These squares transport every actual lift
and its anchor. The resulting kernel correction is natural in coefficients and in the
test object, independently of any choice of a projective factor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ComposableArrows C 3} (hS : S.Exact)
  (H H' : C ⥤ D) [H.Additive] [H'.Additive] (η : H ⟶ H') (P : D)

local notation "B" => hS.fourTermBoundaryTransport H
local notation "B'" => hS.fourTermBoundaryTransport H'
local notation "U" => cokernel (H.map (S.map' 0 1))
local notation "V" => kernel (H.map (S.map' 2 3))
local notation "a" => cokernel.map (H.map (S.map' 0 1)) (H'.map (S.map' 0 1))
  (η.app (S.obj' 0)) (η.app (S.obj' 1)) (η.naturality (S.map' 0 1))
local notation "b" => kernel.map (H.map (S.map' 2 3)) (H'.map (S.map' 2 3))
  (η.app (S.obj' 2)) (η.app (S.obj' 3)) (η.naturality (S.map' 2 3))

/-- The actual coefficient square transports every categorical boundary lift. -/
def coefficientBoundaryLiftFiberMap (y : P ⟶ V) :
    { z : P ⟶ U // z ≫ B = y } →
      { z : P ⟶ cokernel (H'.map (S.map' 0 1)) // z ≫ B' = y ≫ b } :=
  anchoredKernelLiftFiberMap B P B'
    (Arrow.homMk a b (hS.fourTermBoundaryTransport_coefficient_naturality H H' η)) y

/-- Transporting the original actual anchor gives an actual anchor for the target coefficient. -/
theorem coefficientBoundaryLift_anchor (y : P ⟶ V) (z₀ : P ⟶ U) (hz₀ : z₀ ≫ B = y) :
    (z₀ ≫ a) ≫ B' = y ≫ b := by
  exact anchoredKernelLiftFiberMap_anchor B P B'
    (Arrow.homMk a b (hS.fourTermBoundaryTransport_coefficient_naturality H H' η)) y z₀ hz₀

/-- The kernel correction of a transported lift is its original correction followed by the
native map. -/
theorem coefficientBoundaryLift_kernel_coordinate (y : P ⟶ V) (z₀ : P ⟶ U)
    (hz₀ : z₀ ≫ B = y) (z : { z : P ⟶ U // z ≫ B = y }) :
    hS.categoricalBoundaryLiftFiberEquivKernel H' P (y ≫ b) (z₀ ≫ a)
        (hS.coefficientBoundaryLift_anchor H H' η P y z₀ hz₀)
        (hS.coefficientBoundaryLiftFiberMap H H' η P y z) =
      hS.categoricalBoundaryLiftFiberEquivKernel H P y z₀ hz₀ z ≫
        kernel.map B B' a b (hS.fourTermBoundaryTransport_coefficient_naturality H H' η).symm := by
  exact anchoredKernelLiftFiberMap_coordinate B P B'
    (Arrow.homMk a b (hS.fourTermBoundaryTransport_coefficient_naturality H H' η)) y z₀ hz₀ z

/-- Coefficient transport commutes with precomposition of the actual test-object map. -/
theorem coefficientBoundaryLift_precomp {Q : D} (f : Q ⟶ P)
    (y : P ⟶ V) (z : { z : P ⟶ U // z ≫ B = y }) :
    hS.coefficientBoundaryLiftFiberMap H H' η Q (f ≫ y)
        ⟨f ≫ z.val, by rw [Category.assoc, z.property]⟩ =
      ⟨f ≫ (hS.coefficientBoundaryLiftFiberMap H H' η P y z).val, by
        rw [Category.assoc, (hS.coefficientBoundaryLiftFiberMap H H' η P y z).property,
          ← Category.assoc]⟩ := by
  apply Subtype.ext
  exact (Category.assoc f z.val a).symm

end CategoryTheory.ComposableArrows.Exact
