/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PerfectRightOrderableGroup

/-!
# Testing the perfect right-orderable group witness

Extract the group, its right-invariant order and its perfectness from the public statement.
-/

open MathlibExt.GroupTheory.PerfectRightOrderableGroupKourovka2Problem71Wanted

example : ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (_ : Group.FG G) (o : LinearOrder G),
    commutator G = ⊤ ∧ ∀ a b c : G, o.le a b → o.le (a * c) (b * c) := by
  obtain ⟨G, group, hne, hfg, ⟨o, ho⟩, hperfect⟩ := perfectRightOrderableGroupExists_holds
  exact ⟨G, group, hne, hfg, o, hperfect, ho⟩
