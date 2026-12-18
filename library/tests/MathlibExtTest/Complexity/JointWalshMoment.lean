/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.JointWalshMoment
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (u v : BoolCube 3 → ℝ) := joint_walsh_moment (fun b : Bool => if b then u else v)
