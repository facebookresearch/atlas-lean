/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.GaussianNoiseMultilinear
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (a : Finset (Fin 3) → ℝ) (z : Fin 3 → ℝ) :=
  gaussian_noise_multilinear 3 a z ⟨-1/2, by constructor <;> norm_num⟩
