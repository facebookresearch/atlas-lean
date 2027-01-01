/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.EndomorphismFixedSubgroupInert

namespace MathlibExt.GroupTheory.EndomorphismFixedSubgroupInertKourovka19Problem105Wanted.Tests

-- A retraction that kills the second generator, tested on an arbitrary subgroup.
example (K : Subgroup (FreeGroup (Fin 2))) :
    let φ := FreeGroup.lift fun i : Fin 2 => if i = 0 then FreeGroup.of i else 1
    subgroupRank (MonoidHom.eqLocus φ (MonoidHom.id _) ⊓ K) ≤ subgroupRank K :=
  endomorphismFixedSubgroupInert_holds 2 _ K

-- The statement includes the free group on no generators.
example (φ : FreeGroup (Fin 0) →* FreeGroup (Fin 0)) :
    IsInert (MonoidHom.eqLocus φ (MonoidHom.id _)) :=
  endomorphismFixedSubgroupInert_holds 0 φ

end MathlibExt.GroupTheory.EndomorphismFixedSubgroupInertKourovka19Problem105Wanted.Tests
