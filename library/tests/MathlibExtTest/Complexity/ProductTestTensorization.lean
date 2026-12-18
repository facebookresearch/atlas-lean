/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProductTestTensorization
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example (w : Fin 3 → ℝ) (hw : (∀ a, 0 ≤ w a) ∧ (∑ a, w a) = 1) :=
  product_test_tensorization w hw ⟨1 / 2, by norm_num, by norm_num⟩ 2 3 (by norm_num) (by norm_num)
