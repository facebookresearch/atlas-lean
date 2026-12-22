/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SylowCoveredByOtherSylows

/-!
# Tests for Sylow subgroups covered by the other Sylow subgroups

Even the identity in the covering assertion must be witnessed by a *different* Sylow subgroup.
-/

open MathlibExt.GroupTheory.SylowCoveredByOtherSylowsKourovka2Problem30Wanted

example (p : ℕ) (hp : p.Prime) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G), Nontrivial (Sylow p G) := by
  obtain ⟨G, instG, finG, P, hP⟩ := sylowCoveredByOtherSylows_holds p hp
  obtain ⟨Q, hQ, _⟩ := Set.mem_iUnion₂.mp (hP (show (1 : G) ∈ P from P.one_mem))
  exact ⟨G, instG, finG, ⟨Q, P, hQ⟩⟩
