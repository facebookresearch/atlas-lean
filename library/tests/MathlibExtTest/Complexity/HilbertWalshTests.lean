/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HilbertWalshTests
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f g : BoolCube 3 → ℝ) := (hilbert_walsh_tests f g).2.1
