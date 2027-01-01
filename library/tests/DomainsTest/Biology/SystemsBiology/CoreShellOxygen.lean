/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.SystemsBiology.CoreShellOxygen
import Mathlib.Tactic.NormNum

/-! # Threshold and saturation tests for the transplant oxygen response -/

open Domains.Biology.SystemsBiology.CoreShellOxygen

example : oxygenResponse 1 3 (-1) = 1 / 2 := by norm_num [oxygenResponse]

example : oxygenResponse 1 3 1 = 0 := by norm_num [oxygenResponse]

example : oxygenResponse 1 3 2 = 0 := by norm_num [oxygenResponse]

example : LipschitzWith (1 / 2) (oxygenResponse 1 3) := by
  have h := (oxygenResponse_bounds (c₀ := 1) (c₁ := 3) (by norm_num) (by norm_num)).2.2
  convert h using 1
  apply NNReal.eq
  norm_num
