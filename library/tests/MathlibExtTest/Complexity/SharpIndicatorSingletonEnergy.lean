/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharpIndicatorSingletonEnergy
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {f : BoolCube 4 → ℝ} (hf : ∀ x, f x = 0 ∨ f x = 1) :=
  (sharp_indicator_singleton_energy f hf).2
