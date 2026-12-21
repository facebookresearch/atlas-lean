/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.NoisyXorStableInfluence
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (i : Fin n) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :=
  (noisy_xor_stable_influence (cubeChi n {i}) (cubeChi_eq_one_or_neg_one {i}) r 0 hr le_rfl).1 i
