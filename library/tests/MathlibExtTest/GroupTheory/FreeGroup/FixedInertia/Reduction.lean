/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.Reduction

namespace FreeGroup.FixedInertia.Tests

-- Killing one of two generators gives a noninjective endomorphism.
example (S : Finset (FreeGroup Bool)) :
    ∃ T : Finset (FreeGroup Bool), T.card ≤ S.card ∧ Subgroup.closure (T : Set _) =
      MonoidHom.eqLocus (FreeGroup.lift fun i : Bool => if i then FreeGroup.of true else 1)
        (MonoidHom.id _) ⊓ Subgroup.closure (S : Set _) :=
  fixed_intersection_bound (.ofFreeGroup Bool) _ S

end FreeGroup.FixedInertia.Tests
