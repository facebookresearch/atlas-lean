/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Main

open MathlibExt.GroupTheory.LinearGroupWithoutLawFreeSubgroupKourovka1Problem88Wanted

example : charZeroLinearGroupWithoutLawHasFreeSubgroup :=
  charZeroLinearGroupWithoutLawHasFreeSubgroup_holds

example {K : Type} [Field K] [CharZero K] (n : ℕ) (G : Subgroup (GL (Fin n) K))
    (h : ∀ w : FreeGroup ℕ, w ≠ 1 → ∃ f : ℕ → G, FreeGroup.lift f w ≠ 1) :
    ∃ f : FreeGroup (Fin 2) →* G, Function.Injective f :=
  charZeroLinearGroupWithoutLawHasFreeSubgroup_holds K n G h
