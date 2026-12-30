/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.GapCover.RandomResidues
import Mathlib.Tactic

open Finset MathlibExt.NumberTheory.GapCover
open scoped BigOperators

-- The two points coincide modulo five.
example : (𝔼 a : Draw {5}, avoids a {2, 7}) = 4 / 5 := by
  rw [expect_avoids (by simp)]
  norm_num

-- Modulo three they are distinct.
example : (𝔼 a : Draw {3, 5}, avoids a {2, 7}) = 4 / 15 := by
  rw [expect_avoids (by simp)]
  norm_num

example (a : Draw {2, 3}) : avoids a {7} * avoids a {7} = avoids a {7} := by
  rw [← avoids_union, union_idempotent]
