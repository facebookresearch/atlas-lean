/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SpectralTestMixtureGap
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : Bool → BoolCube 2 → ℝ) := spectral_test_mixture_gap (fun _ : Bool => (1/2:ℝ))
  (by intro; norm_num) (by norm_num [Fintype.sum_bool]) (fun _ => 1) (by intro; norm_num) f
