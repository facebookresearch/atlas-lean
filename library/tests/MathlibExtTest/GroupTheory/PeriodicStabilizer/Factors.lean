/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicStabilizer.Factors

/-! The trivial subgroup satisfies the relative condition in every ambient subgroup. -/

open MathlibExt.GroupTheory.PeriodicStabilizer

example {G : Type} [Group G] (U : Subgroup G) : MalnormalIn U ⊥ :=
  fun _ _ _ h ne => (ne h).elim
