/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimalNormal

/-!
# Tests for minimal normal subgroups

* The trivial subgroup is not minimal normal.
* A nontrivial finite group has a minimal normal subgroup.
-/

namespace MinimalNormalTest

open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted

example {Q : Type} [Group Q] : ¬ IsMinimalNormal (⊥ : Subgroup Q) :=
  fun h => h.2.1 rfl

example {G : Type} [Group G] [Finite G] [Nontrivial G] : ∃ N : Subgroup G, IsMinimalNormal N :=
  let ⟨N, _, hN⟩ := MathlibExt.GroupTheory.exists_isMinimalNormal (⊤ : Subgroup G) top_ne_bot
  ⟨N, hN⟩

end MinimalNormalTest
