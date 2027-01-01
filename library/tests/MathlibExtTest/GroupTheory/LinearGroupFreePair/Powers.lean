/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.LinearGroupFreePair.Powers

open MathlibExt.GroupTheory.LinearGroupFreePair

example {K : Type} [Field K] [CharZero K] [Countable K] (n : ℕ)
    (S : Submonoid (Mat n K)) [Finite S] {X Y : Mat n K} (hx : X ∈ S) (hy : Y ∈ S)
    (hX : IsUnit X) (hY : IsUnit Y) : ∃ m : ℕ, 0 < m ∧ Commute (X ^ m) (Y ^ m) := by
  obtain ⟨m, hm, h⟩ := finite_powers K n
  exact ⟨m, hm, h S inferInstance _ hx hX _ hy hY⟩
