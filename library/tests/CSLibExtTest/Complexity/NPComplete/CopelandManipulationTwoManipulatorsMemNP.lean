/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.CopelandManipulationTwoManipulatorsMemNP
import Mathlib.Tactic.NormNum

/-! # Tests for the membership of COPELAND^α MANIPULATION with two manipulators in NP -/

open MetaMathlibExt.Complexity.NPComplete.CopelandManipulationTwoManipulators

-- The statement for `0 < α < 1` and `α ≠ 1/2`, at `α = 1/3`.
example : copelandManipulationDec (1 / 3) ∈ Cslib.Complexity.NP :=
  copelandManipulation_mem_NP (1 / 3) (by norm_num) (by norm_num) (by norm_num)

-- The general form at values outside `0 < α < 1`, `α ≠ 1/2`: `α = 1/2`, the endpoints `α = 0`
-- and `α = 1`, and a negative `α`.
example : copelandManipulationDec (1 / 2) ∈ Cslib.Complexity.NP :=
  copelandManipulationDec_mem_NP (1 / 2)

example : copelandManipulationDec 0 ∈ Cslib.Complexity.NP := copelandManipulationDec_mem_NP 0

example : copelandManipulationDec 1 ∈ Cslib.Complexity.NP := copelandManipulationDec_mem_NP 1

example : copelandManipulationDec (-2 / 5) ∈ Cslib.Complexity.NP :=
  copelandManipulationDec_mem_NP (-2 / 5)
