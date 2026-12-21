/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AllEqualBinaryExpansion
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := (all_equal_binary_expansion 3).2 (by decide)
example := (all_equal_binary_expansion 0).1 (fun _ => 1)
