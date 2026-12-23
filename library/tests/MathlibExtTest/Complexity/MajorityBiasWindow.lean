/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MajorityBiasWindow
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := majority_bias_window (1/8) (by norm_num) 101 (by decide) ⟨3/5, by norm_num, by norm_num⟩
