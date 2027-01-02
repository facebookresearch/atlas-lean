/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeGroup.FixedInertia.FiniteTrace

namespace FreeGroup.FixedInertia.Tests

-- A single stage works on all words in the two selected elements, even in infinite rank.
example (U : ℕ → Subgroup (FreeGroup ℕ)) (hU : Antitone U)
    (f : FreeGroup Bool →* ↥(⨅ i, U i)) :
    ∃ (n : ℕ) (q : U n →* ↥(⨅ i, U i)),
      q.comp ((Subgroup.inclusion (iInf_le U n)).comp f) = f := by
  obtain ⟨n, q, h⟩ := finite_retraction (FreeGroupBasis.ofFreeGroup ℕ) U hU
    (fun j => f (FreeGroup.of j))
  exact ⟨n, q, FreeGroup.ext_hom _ _ h⟩

end FreeGroup.FixedInertia.Tests
