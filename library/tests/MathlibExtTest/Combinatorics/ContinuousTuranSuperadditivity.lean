/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.ContinuousTuranSuperadditivity

open MetaMathlibExt

-- The empty pattern admits no avoiding competitors; both sides are zero.
example : opx 2 (∅ : Set (ℝ × ℝ)) + opx 3 ∅ = 0 ∧ opx (2 + 3) ∅ = 0 := by
  simp [opx_empty]

-- For a one-point pattern, the only avoiding competitor is the empty set.
example : opx 2 ({(1, 0)} : Set (ℝ × ℝ)) + opx 3 {(1, 0)} = 0 ∧ opx (2 + 3) {(1, 0)} = 0 := by
  simp [(osat_singleton_and_opx_singleton (p := (1, 0)) _).2]

example (P : Set (ℝ × ℝ)) : opx 2 P + opx 3 P ≤ opx 5 P := by
  have h := opx_superadditive P (m := 2) (n := 3) (by norm_num) (by norm_num)
  rwa [show (2 : ℝ) + 3 = 5 by norm_num] at h
