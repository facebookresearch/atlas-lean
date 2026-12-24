/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DisjointChannelCapacity

open InformationTheory Real Finset

-- Two one-letter branches have zero internal capacity, but their sum transmits a full bit.
example := by
  let k := fun (_ _ : Unit) => (1 : ℝ)
  have norm : ∀ i, (∀ j, 0 ≤ k i j) ∧ (∑ j, k i j) = 1 := by simp [k]
  have cap : IsGreatest {v | ∃ p : Unit → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      v = (∑ y, negMulLog (∑ x, p x * k x y)) - ∑ x, p x * ∑ y, negMulLog (k x y)} 0 := by
    refine ⟨⟨fun _ => 1, by simp, by simp, by simp [k]⟩, ?_⟩
    rintro _ ⟨p, _, pn, rfl⟩; simp at pn; simp [k, pn]
  exact (disjoint_channel_capacity k k norm norm 0 0 cap cap).1
