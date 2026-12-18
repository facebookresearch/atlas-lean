/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Mathlib/CategoryTheory/LocallyCartesianClosed/Over.lean` (Mathlib):
Repository: https://github.com/leanprover-community/mathlib4
Revision: fc4f59e577feb1a4956671bc04ac18aaaf8cd842
Copyright (c) 2025 Sina Hazratpour. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Sina Hazratpour
-/

module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.ExponentiableMorphism
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Sections

/-!
# Exponentiability from an exponential in the target slice

For `f : A ⟶ B` with a chosen pullback functor along `f`, if `Over.mk f` is closed in
`Over B` for some Cartesian structure on `Over B`, and a pullback along
`curryRightUnitorHom (Over.mk f)` is chosen, then `f` has a dependent product. The category
and its other slices need not be closed or have pullbacks.
-/

@[expose] public section

namespace CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] {A B : C} (f : A ⟶ B)
variable [ChosenPullbacksAlong f] [CartesianMonoidalCategory (Over B)]

/-- For `f : A ⟶ B` with a chosen pullback functor and any Cartesian structure on
`Over B`, the functor `toOver (Over.mk f) ⋙ (Over.mk f).iteratedSliceForward` is
naturally isomorphic to the chosen pullback functor along `f`. -/
noncomputable def toOverIteratedSliceForwardIsoChosenPullback :
    toOver (Over.mk f) ⋙ (Over.mk f).iteratedSliceForward ≅
      ChosenPullbacksAlong.pullback f :=
  conjugateIsoEquiv
    ((Over.mk f).iteratedSliceEquiv.symm.toAdjunction.comp (forgetAdjToOver (Over.mk f)))
    (ChosenPullbacksAlong.mapPullbackAdj f)
    (eqToIso (Over.iteratedSliceBackward_forget (Over.mk f)))

namespace ExponentiableMorphism

variable [Closed (Over.mk f)]
variable [ChosenPullbacksAlong (curryRightUnitorHom (Over.mk f))]

/-- Let `f : A ⟶ B` have a chosen pullback functor, let `Over B` carry any Cartesian structure
for which `Over.mk f` is closed, and choose a pullback along
`curryRightUnitorHom (Over.mk f)`. Then
`(Over.mk f).iteratedSliceBackward ⋙ Over.sections (Over.mk f)` is right adjoint to the chosen
pullback along `f`, so it is a dependent product along `f`. -/
@[instance_reducible]
noncomputable def ofClosedOver : ExponentiableMorphism f := by
  letI : BraidedCategory (Over B) := .ofCartesianMonoidalCategory
  exact
    { pushforward := (Over.mk f).iteratedSliceBackward ⋙ Over.sections (Over.mk f)
      pullbackPushforwardAdj :=
        ((Over.toOverSectionsAdj (Over.mk f)).comp
          (Over.mk f).iteratedSliceEquiv.toAdjunction).ofNatIsoLeft
            (toOverIteratedSliceForwardIsoChosenPullback f) }

end ExponentiableMorphism

end CategoryTheory
