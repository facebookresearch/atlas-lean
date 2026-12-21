/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThreeBlockParityImmunity
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example := (three_block_parity_immunity 2 (by decide)).2
