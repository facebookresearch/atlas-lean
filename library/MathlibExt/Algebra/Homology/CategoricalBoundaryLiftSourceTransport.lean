/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CategoricalFourTermBoundaryLiftFibers
public import MathlibExt.Algebra.Homology.ExactFourTermBoundarySourceNaturality

/-!
# Original-sequence transport of categorical boundary lifts

A morphism of the actual original four-term sequences induces the native quotient and
kernel maps after coefficients. Its earned boundary square transports all anchored lifts
and kernel corrections through the same generic fiber construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S T : ComposableArrows C 3} (hS : S.Exact) (hT : T.Exact)
  (φ : S ⟶ T) (H : C ⥤ D) [H.Additive] (P : D)

local notation "B" => hS.fourTermBoundaryTransport H
local notation "B'" => hT.fourTermBoundaryTransport H
local notation "U" => cokernel (H.map (S.map' 0 1))
local notation "V" => kernel (H.map (S.map' 2 3))
local notation "a" => cokernel.map (H.map (S.map' 0 1)) (H.map (T.map' 0 1))
  (H.map (φ.app 0)) (H.map (φ.app 1))
  (by simpa only [Functor.map_comp] using congrArg H.map
    (φ.naturality (homOfLE (show (0 : Fin 4) ≤ 1 by decide))))
local notation "b" => kernel.map (H.map (S.map' 2 3)) (H.map (T.map' 2 3))
  (H.map (φ.app 2)) (H.map (φ.app 3))
  (by simpa only [Functor.map_comp] using congrArg H.map
    (φ.naturality (homOfLE (show (2 : Fin 4) ≤ 3 by decide))))

/-- The actual source-sequence square transports every original boundary lift. -/
def sourceBoundaryLiftFiberMap (y : P ⟶ V) :
    { z : P ⟶ U // z ≫ B = y } →
      { z : P ⟶ cokernel (H.map (T.map' 0 1)) // z ≫ B' = y ≫ b } :=
  anchoredKernelLiftFiberMap B P B'
    (Arrow.homMk a b (hS.fourTermBoundaryTransport_source_naturality hT φ H)) y

/-- The original anchor transports along that same derived source square. -/
theorem sourceBoundaryLift_anchor (y : P ⟶ V) (z₀ : P ⟶ U) (hz₀ : z₀ ≫ B = y) :
    (z₀ ≫ a) ≫ B' = y ≫ b :=
  anchoredKernelLiftFiberMap_anchor B P B'
    (Arrow.homMk a b (hS.fourTermBoundaryTransport_source_naturality hT φ H)) y z₀ hz₀

/-- The transported kernel correction is the native map of the earned source boundary square. -/
theorem sourceBoundaryLift_kernel_coordinate (y : P ⟶ V) (z₀ : P ⟶ U)
    (hz₀ : z₀ ≫ B = y) (z : { z : P ⟶ U // z ≫ B = y }) :
    hT.categoricalBoundaryLiftFiberEquivKernel H P (y ≫ b) (z₀ ≫ a)
        (hS.sourceBoundaryLift_anchor hT φ H P y z₀ hz₀)
        (hS.sourceBoundaryLiftFiberMap hT φ H P y z) =
      hS.categoricalBoundaryLiftFiberEquivKernel H P y z₀ hz₀ z ≫
        kernel.map B B' a b (hS.fourTermBoundaryTransport_source_naturality hT φ H).symm :=
  anchoredKernelLiftFiberMap_coordinate B P B'
    (Arrow.homMk a b (hS.fourTermBoundaryTransport_source_naturality hT φ H)) y z₀ hz₀ z

end CategoryTheory.ComposableArrows.Exact
