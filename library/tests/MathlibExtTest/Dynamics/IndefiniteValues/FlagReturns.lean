/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.FlagReturns
import Mathlib.Tactic.NormNum

/-! # A return with a fixed frame -/

namespace MathlibExt.Dynamics.IndefiniteValues

example {y : M3} (h : y.det ≠ 0) {γ : M3} (hγ : Change γ)
    (he : y = shear 2 * y * γ) : ¬ NoNull y := by
  intro hn
  have hp : gram 1 = pencil 0 := pull_one J
  exact no_flag_return (k := 1) h hn (by norm_num : (1 : ℝ) ≤ 2) hγ
    (by simpa using he) hp (by norm_num [Matrix.trace_fin_three])
    (by norm_num [Matrix.trace_fin_three]) (by simp) (by simp) (by simp [Flag])

example : ¬ NoNull 1 := by
  intro h
  have he := h ![1,0,0] (by rw [gram, pull_one, standard_value]; simp [realCol])
  simpa using congrFun he 0

end MathlibExt.Dynamics.IndefiniteValues
