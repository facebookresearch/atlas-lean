/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Universal boundaries of exact four-term sequences

For an exact sequence `X₀ → X₁ → X₂ → X₃`, the middle map factors epically
through the kernel of the last map. This factor is the cokernel of the first
map. The resulting boundary isomorphism and universal descent are earned
from the two adjacent exact rows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vC uC

namespace CategoryTheory.ComposableArrows.Exact

open CategoryTheory Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {S : ComposableArrows C 3} (hS : S.Exact)

local notation "u" => S.map' 0 1
local notation "d" => S.map' 1 2
local notation "v" => S.map' 2 3

/-- The middle map factors through the kernel of the last map. -/
def fourTermConnectingLift : S.obj' 1 ⟶ kernel v :=
  kernel.lift v d (hS.toIsComplex.zero' 1 2 3)

/-- Kernel inclusion after the connecting factor is the original middle map. -/
@[reassoc]
theorem fourTermConnectingLift_ι : hS.fourTermConnectingLift ≫ kernel.ι v = d :=
  kernel.lift_ι _ _ _

/-- The first map is annihilated by the connecting factor. -/
theorem fourTermFirst_comp_connectingLift : u ≫ hS.fourTermConnectingLift = 0 := by
  apply (cancel_mono (kernel.ι v)).1
  rw [Category.assoc, hS.fourTermConnectingLift_ι, zero_comp]
  exact hS.toIsComplex.zero' 0 1 2

/-- The connecting factor is epic by exactness at the second interior object. -/
instance fourTermConnectingLift_epi : Epi hS.fourTermConnectingLift :=
  (hS.exact' 1 2 3).epi_kernelLift

/-- Factoring through the following kernel retains exactness of the preceding row. -/
theorem fourTermConnectingLiftRow_exact :
    (ShortComplex.mk u hS.fourTermConnectingLift hS.fourTermFirst_comp_connectingLift).Exact := by
  let T := ShortComplex.mk u hS.fourTermConnectingLift hS.fourTermFirst_comp_connectingLift
  let U := hS.sc' 0 1 2
  let φ : T ⟶ U := {
    τ₁ := 𝟙 _
    τ₂ := 𝟙 _
    τ₃ := kernel.ι v
    comm₁₂ := by simp
    comm₂₃ := by rw [Category.id_comp, hS.fourTermConnectingLift_ι] }
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 (hS.exact' 0 1 2)

/-- The connecting factor is a limiting cokernel cofork of the first map. -/
def fourTermConnectingLiftIsCokernel :
    IsColimit (CokernelCofork.ofπ hS.fourTermConnectingLift
      hS.fourTermFirst_comp_connectingLift) :=
  hS.fourTermConnectingLiftRow_exact.gIsCokernel

/-- The boundary is canonically both the first cokernel and the last kernel. -/
def fourTermBoundaryIso : cokernel u ≅ kernel v :=
  (cokernelIsCokernel u).coconePointUniqueUpToIso hS.fourTermConnectingLiftIsCokernel

/-- The quotient projection followed by the boundary chart is the connecting factor. -/
@[reassoc]
theorem fourTermBoundaryIso_π : cokernel.π u ≫ hS.fourTermBoundaryIso.hom =
    hS.fourTermConnectingLift :=
  (cokernelIsCokernel u).comp_coconePointUniqueUpToIso_hom
    hS.fourTermConnectingLiftIsCokernel WalkingParallelPair.one

/-- The quotient-kernel boundary retains the original middle map. -/
@[reassoc]
theorem fourTermBoundaryIso_π_ι :
    cokernel.π u ≫ hS.fourTermBoundaryIso.hom ≫ kernel.ι v = d := by
  rw [← Category.assoc, hS.fourTermBoundaryIso_π, hS.fourTermConnectingLift_ι]

/-- Maps annihilating the first arrow descend from the kernel boundary. -/
def fourTermBoundaryDesc {Y : C} (f : S.obj' 1 ⟶ Y) (hf : u ≫ f = 0) : kernel v ⟶ Y :=
  hS.fourTermBoundaryIso.inv ≫ cokernel.desc u f hf

/-- The universal boundary descent has the prescribed representative values. -/
@[reassoc]
theorem fourTermConnectingLift_desc {Y : C} (f : S.obj' 1 ⟶ Y) (hf : u ≫ f = 0) :
    hS.fourTermConnectingLift ≫ hS.fourTermBoundaryDesc f hf = f := by
  rw [← hS.fourTermBoundaryIso_π, fourTermBoundaryDesc, Category.assoc,
    Iso.hom_inv_id_assoc, cokernel.π_desc]

/-- The boundary descent is unique. -/
theorem fourTermBoundaryDesc_unique {Y : C} (f : S.obj' 1 ⟶ Y) (hf : u ≫ f = 0)
    (g : kernel v ⟶ Y) (hg : hS.fourTermConnectingLift ≫ g = f) :
    g = hS.fourTermBoundaryDesc f hf := by
  apply (cancel_epi hS.fourTermConnectingLift).1
  rw [hg, hS.fourTermConnectingLift_desc]

variable {T : ComposableArrows C 3} (hT : T.Exact) (φ : S ⟶ T)

/-- The canonical boundary identifies quotient and kernel maps of any exact-sequence morphism. -/
theorem fourTermBoundaryIso_naturality :
    hS.fourTermBoundaryIso.hom ≫ kernel.map v (T.map' 2 3)
        (φ.app 2) (φ.app 3) (φ.naturality (homOfLE (show (2 : Fin 4) ≤ 3 by decide))) =
      cokernel.map u (T.map' 0 1) (φ.app 0) (φ.app 1)
        (φ.naturality (homOfLE (show (0 : Fin 4) ≤ 1 by decide))) ≫
        hT.fourTermBoundaryIso.hom := by
  apply (cancel_mono (kernel.ι (T.map' 2 3))).1
  apply (cancel_epi (cokernel.π u)).1
  simp only [Category.assoc, kernel.map, kernel.lift_ι_assoc,
    hS.fourTermBoundaryIso_π_ι_assoc, cokernel.map, cokernel.π_desc_assoc,
    hT.fourTermBoundaryIso_π_ι]
  exact φ.naturality (homOfLE (show (1 : Fin 4) ≤ 2 by decide))

end CategoryTheory.ComposableArrows.Exact
