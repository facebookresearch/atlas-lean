/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixedNoisyScoreMoments
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : Fin 3 → BoolCube 2 → ℝ) := mixed_noisy_score_moments (by decide : 0 < 3) f
