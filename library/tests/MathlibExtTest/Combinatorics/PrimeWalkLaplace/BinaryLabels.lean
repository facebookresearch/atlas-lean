/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PrimeWalkLaplace.BinaryLabels

/-!
# Alternating colors with the identity label
-/

open MathlibExt.Combinatorics.PrimeWalk

example (k : ℕ) : ∃ n : ℕ, k ≤ n := by
  apply unbounded_labels (c := fun n => ⟨n % 2, by omega⟩) (L := id) _ k
  intro x p hp _
  exact Nat.lt_add_of_pos_right hp.pos
