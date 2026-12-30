/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ZetaTwelfthMoment.LogPhase

open Finset MetaMathlibExt.ZetaTwelfthMoment
open scoped Real

-- Equality in the height restriction is allowed.
example (N : ℕ) : ‖∑ j ∈ range N, oscillation 1 (1 + j)‖ ≤ |Real.cot (π / 8)| :=
  oscillation_sum one_pos zero_le_one (by simp) N
