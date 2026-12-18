/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

open Metric

namespace MathlibExtTest.NormedModuleConnected

/-! The punctured unit disc in `ℂ` is path-connected, and the complement of a closed disc of any
real radius is connected. -/

example : IsPathConnected (ball (0 : ℂ) 1 \ {0}) :=
  isPathConnected_ball_diff_singleton (by rw [Complex.rank_real_complex]; norm_num) 0 one_pos

example (r : ℝ) : IsConnected (closedBall (0 : ℂ) r)ᶜ :=
  isConnected_compl_closedBall (by rw [Complex.rank_real_complex]; norm_num) 0 r

end MathlibExtTest.NormedModuleConnected
