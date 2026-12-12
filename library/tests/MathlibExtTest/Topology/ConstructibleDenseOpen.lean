/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.ConstructibleDenseOpen

/-!
# Tests for dense open subsets of constructible sets
-/

@[expose] public section

namespace MathlibExtTest.Topology.ConstructibleDenseOpen

/-- The whole space contains a dense open subset of its closure. -/
example {X : Type} [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X] :
    ∃ W : Set X, IsOpen W ∧ W ∩ closure Set.univ ⊆ Set.univ ∧
      closure Set.univ ⊆ closure (W ∩ closure Set.univ) :=
  Topology.IsConstructible.univ.exists_isOpen_inter_closure_subset_and_dense

end MathlibExtTest.Topology.ConstructibleDenseOpen
