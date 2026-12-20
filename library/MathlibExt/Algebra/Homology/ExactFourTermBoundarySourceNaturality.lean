/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryTransport

/-!
# Original-sequence naturality of transported boundaries

A morphism of the original exact four-term sequences induces native cokernel and kernel
maps after any additive coefficient functor. These maps commute with the transported
boundary without requiring preservation of limits or colimits. The result retains the
original middle-map square rather than postulating a boundary agreement.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC vD uD

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S T : ComposableArrows C 3} (hS : S.Exact) (hT : T.Exact)
  (φ : S ⟶ T) (H : C ⥤ D) [H.Additive]

/-- The native mapped quotient and kernel squares commute with the universal boundary. -/
theorem fourTermBoundaryTransport_source_naturality :
    cokernel.map (H.map (S.map' 0 1)) (H.map (T.map' 0 1))
        (H.map (φ.app 0)) (H.map (φ.app 1))
        (by simpa only [Functor.map_comp] using congrArg H.map
          (φ.naturality (homOfLE (show (0 : Fin 4) ≤ 1 by decide)))) ≫
      hT.fourTermBoundaryTransport H =
    hS.fourTermBoundaryTransport H ≫
      kernel.map (H.map (S.map' 2 3)) (H.map (T.map' 2 3))
        (H.map (φ.app 2)) (H.map (φ.app 3))
        (by simpa only [Functor.map_comp] using congrArg H.map
          (φ.naturality (homOfLE (show (2 : Fin 4) ≤ 3 by decide)))) := by
  apply (cancel_mono (kernel.ι (H.map (T.map' 2 3)))).1
  apply (cancel_epi (cokernel.π (H.map (S.map' 0 1)))).1
  simp only [Category.assoc, cokernel.map, cokernel.π_desc_assoc,
    kernel.map, kernel.lift_ι_assoc, hS.fourTermBoundaryTransport_π_ι_assoc,
    hT.fourTermBoundaryTransport_π_ι]
  exact (by simpa only [Functor.map_comp] using congrArg H.map
    (φ.naturality (homOfLE (show (1 : Fin 4) ≤ 2 by decide)))).symm

end CategoryTheory.ComposableArrows.Exact
