/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Authorship is recorded in the source provenance.
module

public import MathlibExt.AlgebraicGeometry.DescentAction

/-!
# Injectivity of relative graphs

The graph `X ⟶ X ×_S Y` of `f : X ⟶ Y` over `g : Y ⟶ S` is `DescentAction.unitMap g f`.
It is injective on points, without a separatedness hypothesis.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable {X Y S : Scheme.{u}}

/-- A relative graph is injective on scheme points, without any separatedness
hypothesis. -/
theorem DescentAction.unitMap_injective (f : X ⟶ Y) (g : Y ⟶ S) :
    Function.Injective (DescentAction.unitMap g f) := by
  intro x y hxy
  have h := congrArg (pullback.fst (f ≫ g) g) hxy
  simp only [← Scheme.Hom.comp_apply, DescentAction.unitMap_fst] at h
  change x = y at h
  exact h

end AlgebraicGeometry
