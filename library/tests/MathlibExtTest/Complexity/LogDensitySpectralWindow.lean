/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LogDensitySpectralWindow
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 6 → ℝ) (hf : ∀ x, f x = 0 ∨ f x = 1) :=
  log_density_spectral_window.1 (k := 0) f hf
