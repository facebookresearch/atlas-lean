/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ExactSequenceFamilyEvaluation
public import MathlibExt.Algebra.Homology.ExactFourTermBoundaryTransport

/-!
# Universal boundaries and coefficient maps for exact four-term families

The exactness of a family assembles into an exact sequence in the functor category.
Its quotient-kernel boundary is therefore one natural isomorphism. A coefficient
functor on the category of diagrams transports this boundary and has separate
exactness tests at the two interior terms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vJ uJ vE uE vD uD

namespace CategoryTheory.ComposableArrows

open CategoryTheory Limits

variable {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Q : J ⥤ ComposableArrows E 3) (hQ : ∀ j : J, (Q.obj j).Exact)

local notation "h" => exact_flip_of_pointwise Q hQ
local notation "u" => Q.flip.map' 0 1
local notation "d" => Q.flip.map' 1 2
local notation "v" => Q.flip.map' 2 3

/-- The pointwise exact family has a universal quotient-kernel boundary in the functor category. -/
def fourTermFamilyBoundaryIso : cokernel u ≅ kernel v := h.fourTermBoundaryIso

/-- The global quotient-kernel chart preserves every family middle-map representative. -/
@[reassoc]
theorem fourTermFamilyBoundaryIso_π_ι :
    cokernel.π u ≫ (fourTermFamilyBoundaryIso Q hQ).hom ≫ kernel.ι v = d :=
  h.fourTermBoundaryIso_π_ι

/-- A coefficient functor on diagrams has a canonical map between the two mapped boundaries. -/
def fourTermFamilyBoundaryTransport (H : (J ⥤ E) ⥤ D) [H.Additive] :
    cokernel (H.map u) ⟶ kernel (H.map v) := h.fourTermBoundaryTransport H

/-- The coefficient comparison retains the mapped original middle-map representatives. -/
@[reassoc]
theorem fourTermFamilyBoundaryTransport_π_ι (H : (J ⥤ E) ⥤ D) [H.Additive] :
    cokernel.π (H.map u) ≫ fourTermFamilyBoundaryTransport Q hQ H ≫ kernel.ι (H.map v) =
      H.map d := h.fourTermBoundaryTransport_π_ι H

end CategoryTheory.ComposableArrows
