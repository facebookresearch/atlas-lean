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

public import
  MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicEvenResolutionQuadraticCup

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory MonoidalCategory

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

example (A B : Rep k G) (g : G)
    (hg : ∀ x, x ∈ Subgroup.zpowers g)
    (horder : orderOf g = 2)
    (x : cocycles₁ A) (y : cocycles₁ B) :
    (cyclicTwoCocycleInvariant (A ⊗ B : Rep k G) g
      (cupCocycleOneOne A B x y) : (A ⊗ B : Rep k G)) =
      x g ⊗ₜ[k] B.ρ g (y g) :=
  cyclicTwoCocycleInvariant_cup_of_order_two A B g hg horder x y

end groupCohomology
