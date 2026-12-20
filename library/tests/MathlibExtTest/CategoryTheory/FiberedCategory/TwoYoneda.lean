/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.FiberedCategory.TwoYoneda

/-!
# Tests for evaluation at the identity on functors out of a slice category

For the slice category of arrows into `U`, viewed over the base through its forgetful functor,
the identity functor is cartesian, and evaluating it at the identity of `U` gives the identity of
`U` back, both on all functors over the base and on the cartesian ones.
-/

namespace MathlibExtTest.CategoryTheory.TwoYoneda

open _root_.CategoryTheory _root_.MathlibExt.CategoryTheory.TwoYoneda

variable {𝒮 : Type*} [Category 𝒮] (U : 𝒮)

-- The identity functor of the slice category over `U` is cartesian.
example : IsCartesianFunctor (BasedFunctor.id (slice U)) := fun _ _ _ _ _ _ h => h

-- Evaluating the identity functor of the slice category at `𝟙 U` gives the object `𝟙 U`.
example : ((evalId (Over.forget U) U).obj (BasedFunctor.id (slice U))).1 = Over.mk (𝟙 U) :=
  rfl

-- The same evaluation through the cartesian functors.
example :
    ((cartesianEvalId (Over.forget U) U).obj
      ⟨BasedFunctor.id (slice U), fun _ _ _ _ _ _ h => h⟩).1 = Over.mk (𝟙 U) :=
  rfl

-- Evaluation sends the identity morphism of a functor to the identity of `G(𝟙 U)`.
example : (evalId (Over.forget U) U).map (𝟙 (BasedFunctor.id (slice U))) = 𝟙 _ :=
  (evalId (Over.forget U) U).map_id _

end MathlibExtTest.CategoryTheory.TwoYoneda
