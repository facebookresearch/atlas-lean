/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RandomArcCovering

/-! # The covering criterion and boundary checks for open arcs -/

open MathlibExt.Probability.RandomArcCoveringErdosProblem526Wanted

example (x : AddCircle (1 : ℝ)) {a : ℝ} : (openArc x a).Nonempty ↔ 0 < a := by
  constructor
  · rintro ⟨_, t, ht, rfl⟩
    exact ht.1.trans ht.2
  · intro ha
    exact ⟨_, a / 2, ⟨half_pos ha, half_lt_self ha⟩, rfl⟩

example (x : AddCircle (1 : ℝ)) {a b : ℝ} (hab : a ≤ b) : openArc x a ⊆ openArc x b := by
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t, ⟨ht.1, ht.2.trans_le hab⟩, rfl⟩

example : randomArcsCoverIffShepp := randomArcsCoverIffShepp_holds
