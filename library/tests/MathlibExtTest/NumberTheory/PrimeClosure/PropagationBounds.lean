/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.PropagationBounds

open MathlibExt.NumberTheory.PrimeClosure MathlibExt.NumberTheory.GreenTao

example : ∃ c > (0 : ℝ), ∃ W K : ℕ, 3 ≤ W ∧ 1000 ≤ K ∧
    Bounds W K c (c / 1000) ((c / 1000) ^ 4 * c ^ 2 / 50000000) := by
  let c := min (majorantScale 1) 1
  have hc : 0 < c := lt_min (majorantScale_pos 1) one_pos
  exact ⟨c, hc, propagation_bounds hc (min_le_right ..) (min_le_left ..)
    (by positivity) (by positivity)⟩
