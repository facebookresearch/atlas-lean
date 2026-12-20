/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SignedResamplingFourthMoment
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (f : (Fin 2 → Fin 3) → ℝ) :=
  signed_resampling_fourth_moment f [(0, false), (1, true), (0, false)]
