/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.SquareRootPreyExtinction
import Mathlib.Tactic.NormNum

/-!
# Tests of finite-time prey extinction

These examples exercise
`WantedExt.Biology.SquareRootPreyExtinctionWanted.finite_time_prey_extinction` with positive
parameters. They check extinction from prey population `1 / 4` and predator population `2`,
nonconvergence for `α < β`, and existence for `α > β`.
-/

@[expose] public section

namespace DomainsTest.Biology.Ecology.SquareRootPreyExtinction

open Filter Topology WantedExt.Biology.SquareRootPreyExtinctionWanted

example (x y : ℝ → ℝ) (hsol : IsSolution 1 1 2 x y)
    (hx : x 0 = 1 / 4) (hy : y 0 = 2) :
    ∃ T : ℝ, 0 < T ∧ x T = 0 := by
  refine (finite_time_prey_extinction 1 1 2 (by norm_num) (by norm_num)
    (by norm_num)).1 x y hsol ?_ ?_ ?_ ?_
  · norm_num [hx]
  · norm_num [hx]
  · norm_num [hy]
  · have h4 : Real.sqrt (4 : ℝ) = 2 := by
      convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 1; norm_num
    norm_num [hx, hy, h4]

example : ∃ x y : ℝ → ℝ, IsSolution 1 1 2 x y ∧ 0 < x 0 ∧
    (∃ T : ℝ, 0 < T ∧ x T = 0) ∧
    ¬ Tendsto (fun t => (x t, y t)) atTop (𝓝 ((1 / 4, 3 / 8) : ℝ × ℝ)) := by
  obtain ⟨x, y, hsol, hx0, _, _, _, hT, hnc⟩ :=
    (finite_time_prey_extinction 1 1 2 (by norm_num) (by norm_num) (by norm_num)).2
  refine ⟨x, y, hsol, hx0, hT, ?_⟩
  convert hnc (by norm_num) using 1; norm_num

example : ∃ x y : ℝ → ℝ, IsSolution 2 3 1 x y ∧
    0 < x 0 ∧ 8 * Real.sqrt (x 0) < y 0 ∧ ∃ T : ℝ, 0 < T ∧ x T = 0 := by
  obtain ⟨x, y, hsol, hx0, _, _, hthreshold, hT, _⟩ :=
    (finite_time_prey_extinction 2 3 1 (by norm_num) (by norm_num) (by norm_num)).2
  refine ⟨x, y, hsol, hx0, ?_, hT⟩
  convert hthreshold using 1; norm_num

end DomainsTest.Biology.Ecology.SquareRootPreyExtinction
