/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RandomTableLevelReflection
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (random_table_level_reflection 1).2
