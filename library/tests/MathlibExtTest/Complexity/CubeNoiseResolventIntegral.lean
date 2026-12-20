/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeNoiseResolventIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open scoped Interval

example {n : ℕ} (f : BoolCube n → ℝ) :
    boolFourierCoeff n (fun x => ∫ r in (0:ℝ)..1,boolNoiseOp r f x) ∅ = boolFourierCoeff n f ∅ := by
  simpa using (cube_noise_resolvent_integral f).1 ∅
