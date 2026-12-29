/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.Kingdomino.Propagation

open MetaMathlibExt.Complexity.NPComplete.Kingdomino Reduction

/-- The inventory of `chain i k` has no uncrowned cell of color `wire i k 402`. -/
example (i k : ℕ) : (wire i k 402, 0) ∉ stock (chain i k) := by
  intro h
  obtain ⟨j, hj, he⟩ := chain_colors h
  change wire i k 402 = _ at he
  unfold wire at he
  omega
