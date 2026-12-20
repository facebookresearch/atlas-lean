/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CorrelatedHermiteTests
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example := correlated_hermite_tests ⟨-1, by norm_num, by norm_num⟩ 2 3
example := correlated_hermite_tests ⟨1 / 2, by norm_num, by norm_num⟩ 4 4
