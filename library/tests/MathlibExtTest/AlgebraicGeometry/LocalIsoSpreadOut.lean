/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.LocalIsoSpreadOut

/-!
# Tests for isomorphisms of local rings spread out
-/

@[expose] public section

namespace MathlibExtTest.AlgebraicGeometry.LocalIsoSpreadOut

open _root_.AlgebraicGeometry CategoryTheory

/-- An open immersion restricts to an open immersion around every point. -/
example {Γ Z : Scheme.{0}} (p : Γ ⟶ Z) [IsOpenImmersion p] (ξ : Γ) :
    ∃ U : Γ.Opens, ξ ∈ U ∧ IsOpenImmersion (U.ι ≫ p) :=
  exists_mem_isOpenImmersion_of_isIso_stalkMap p ξ

end MathlibExtTest.AlgebraicGeometry.LocalIsoSpreadOut
