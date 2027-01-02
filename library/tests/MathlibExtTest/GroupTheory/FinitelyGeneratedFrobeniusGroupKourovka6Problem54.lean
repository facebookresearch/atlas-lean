/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FinitelyGeneratedFrobeniusGroupKourovka6Problem54

open MathlibExt.GroupTheory.FinitelyGeneratedFrobeniusGroupKourovka6Problem54Wanted
open MathlibExt.GroupTheory.FrobeniusGroupShared

/-- Unfold the target, retaining the full Frobenius predicate and both group conditions. -/
example : ∃ (G : Type) (_ : Group G) (F H : Subgroup G),
    IsFrobeniusGroup F H ∧ Group.FG G ∧ Infinite G :=
  existsInfiniteFGFrobeniusGroup_holds
