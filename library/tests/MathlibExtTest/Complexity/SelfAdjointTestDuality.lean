/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SelfAdjointTestDuality
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (T : (Bool → ℝ) →ₗ[ℝ] (Bool → ℝ))
    (h : ∀ f g, (∑ i, (1/2:ℝ)*(f i*T g i)) = ∑ i, (1/2:ℝ)*(T f i*g i)) :=
  self_adjoint_test_duality ⟨fun _ => 1 / 2, by simp⟩ (by intro; norm_num)
    T h ⟨0, by norm_num, by norm_num⟩ ⟨1, by norm_num, by norm_num⟩ 1 (by norm_num)
