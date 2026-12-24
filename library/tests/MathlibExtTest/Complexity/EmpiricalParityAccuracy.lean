/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EmpiricalParityAccuracy
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open BooleanCube in
example (f : BoolCube 4 → Bool) := empirical_parity_accuracy f {0, 2}
  ⟨1 / 4, by norm_num, by norm_num⟩ ⟨1 / 8, by norm_num, by norm_num⟩
