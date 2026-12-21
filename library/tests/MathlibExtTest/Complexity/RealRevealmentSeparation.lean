/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RealRevealmentSeparation
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (real_revealment_separation (1/2) 0).2 (by norm_num)
