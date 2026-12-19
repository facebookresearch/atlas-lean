/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.Finset.PrefixSet

/-! # Tests for finite prefix sets -/

open Finset

-- No positions or values are taken from the constant sequence at prefix length zero.
example : prefixIdx 2 0 = ∅ ∧ prefixSet (fun _ : Fin 2 => true) 0 = ∅ := by
  exact ⟨prefixIdx_zero 2, prefixSet_zero _⟩

-- A prefix longer than the input still has just the two available indices.
example : prefixIdx 2 3 = {0, 1} ∧ (prefixIdx 2 3).card = 2 := by
  rw [prefixIdx_ge 2 3 (by decide)]
  decide

-- Both positions hold `true`, so the value finset has exactly one element.
example : prefixSet (fun _ : Fin 2 => true) 3 = {true} ∧
    (prefixSet (fun _ : Fin 2 => true) 3).card = 1 := by
  have h : prefixSet (fun _ : Fin 2 => true) 3 = {true} := by
    ext b
    simp only [mem_prefixSet_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hb⟩
      exact hb.symm
    · rintro rfl
      exact ⟨0, by decide, rfl⟩
  rw [h]
  decide
