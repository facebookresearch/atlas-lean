/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OrderedSwitch.Interval

open OrderedSwitch Equiv Set

/-- A dense orbit in the interval can move zero strictly to the right. -/
example : ∃ L : Subgroup (Perm Segment), Group.FG L ∧ Group.IsPerfect L ∧
    ∃ p ∈ L, 0 < (p ⟨0, by constructor <;> norm_num⟩).val := by
  obtain ⟨L, fg, perf, _, hd⟩ := exists_intervalGroup
  let z : Segment := ⟨0, by constructor <;> norm_num⟩
  let b : Segment := ⟨1 / 2, by constructor <;> norm_num⟩
  obtain ⟨p, hp, h, _⟩ := hd z z b (by change (0 : ℚ) < 1 / 2; norm_num)
  exact ⟨L, fg, perf, p, hp, h⟩
