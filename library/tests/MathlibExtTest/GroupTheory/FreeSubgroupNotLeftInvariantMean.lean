/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FreeSubgroupNotLeftInvariantMean

/-! # Tests for `FreeSubgroupNotLeftInvariantMean` -/

open MetaMathlibExt

example {G : Type*} [Group G] :
    (∃ H : Subgroup G, Nonempty (H ≃* FreeGroup (Fin 2))) →
      ¬ Nonempty (LeftInvariantMean G) :=
  not_nonempty_leftInvariantMean_of_free_subgroup_rank_two

example : ¬ Nonempty (LeftInvariantMean (FreeGroup (Fin 2))) :=
  not_nonempty_leftInvariantMean_of_free_subgroup_rank_two ⟨⊤, ⟨Subgroup.topEquiv⟩⟩
