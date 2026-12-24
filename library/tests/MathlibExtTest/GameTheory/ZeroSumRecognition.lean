/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ZeroSumRecognition
import Mathlib.Tactic

open MathlibExt.GameTheory.ZeroSumRecognition

example : cross (fun i j : Bool => if i && j then (2 : ℝ) else 0) false false true true = 2 := by
  norm_num [cross]
