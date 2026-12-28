/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharpAlphabetRateComparison
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := (sharp_alphabet_rate_comparison 4 (by norm_num)).2 (1/4) ⟨by norm_num, by norm_num⟩
