/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicEvenResolutionComparison

/-!
# Tests for the explicit cyclic-even resolution comparison
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory MonoidalCategory
open scoped BigOperators

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

example (A : Rep k G) (g : G) :
    shortComplexH2 A ⟶ Rep.FiniteCyclicGroup.normHomCompSub A g :=
  cyclicEvenComparisonHom A g

example (A : Rep k G) (g : G) (b : G → A) :
    (cyclicTwoCocycleInvariant A g
      ⟨d₁₂ A b, d₁₂_apply_mem_cocycles₂ b⟩ : A) =
      A.norm.asHom.hom (b g) :=
  cyclicTwoCocycleInvariant_coboundary A g b

example (A B : Rep k G) (g : G) (x : cocycles₁ A) (y : cocycles₁ B) :
    (cyclicTwoCocycleInvariant (A ⊗ B : Rep k G) g
      (cupCocycleOneOne A B x y) : (A ⊗ B : Rep k G)) =
      ∑ h : G, x h ⊗ₜ[k] B.ρ h (y g) :=
  cyclicTwoCocycleInvariant_cup A B g x y

end groupCohomology
