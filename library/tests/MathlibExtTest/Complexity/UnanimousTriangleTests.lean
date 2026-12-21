/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.UnanimousTriangleTests
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

open BooleanCube in
example (f : BoolCube 1 → Bool) (h : ∀ b, f (fun _ => b) = b) :=
  (unanimous_triangle_tests f f f h h h).1
