/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ForecastingContest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for winner-take-all forecasting contests

* Ten forecasters who all believe $0.95$ all reporting $1$ form a Nash equilibrium.
* Three forecasters who all believe $0.6$ have no Nash equilibrium in which they all report the same
  number.
* Two forecasters who believe $1/2$ reporting $1/2$ form a Nash equilibrium.
* Two forecasters who believe $0.7$: both reporting $1$ is a Nash equilibrium, both reporting $0.7$
  is not.

The examples assume no hypothesis; every hypothesis of the theorems is proved. -/

namespace MathlibExtTest.GameTheory.ForecastingContest

open MathlibExt.GameTheory.ForecastingContest
open scoped unitInterval

/-- Ten forecasters who all believe $0.95$ all reporting $1$ form a Nash equilibrium. -/
example : (contest 10 ⟨19 / 20, by norm_num, by norm_num⟩).IsNash (fun _ => 1) := by
  rw [isNash_const_one_iff (by norm_num)]
  norm_num

/-- Three forecasters who all believe $0.6$ have no Nash equilibrium in which they all report the
same number. -/
example (q : I) : ¬ (contest 3 ⟨3 / 5, by norm_num, by norm_num⟩).IsNash (fun _ => q) := by
  rw [isNash_const_iff (by norm_num)]
  rintro ⟨h1, h2⟩
  rcases lt_or_eq_of_le q.2.2 with hq | hq
  · have := h1 hq
    norm_num at this
  · have := h2 (by rw [hq]; norm_num)
    norm_num at this

/-- Two forecasters who believe $1/2$ reporting $1/2$ form a Nash equilibrium. -/
example : (contest 2 ⟨1 / 2, by norm_num, by norm_num⟩).IsNash
    (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) := by
  rw [isNash_truthful_iff le_rfl]
  norm_num

/-- Two forecasters who believe $0.7$: both reporting $1$ is a Nash equilibrium, both reporting
$0.7$ is not. -/
example : (contest 2 ⟨7 / 10, by norm_num, by norm_num⟩).IsNash (fun _ => 1) ∧
    ¬ (contest 2 ⟨7 / 10, by norm_num, by norm_num⟩).IsNash
      (fun _ => ⟨7 / 10, by norm_num, by norm_num⟩) := by
  rw [isNash_const_one_iff le_rfl, isNash_truthful_iff le_rfl]
  norm_num

end MathlibExtTest.GameTheory.ForecastingContest
