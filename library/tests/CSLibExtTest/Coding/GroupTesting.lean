/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.GroupTesting

open Cslib.CodingTheory.GroupTesting

-- Testing items individually separates all selections, even with no size restriction.
example (N d : ℕ) : IsSeparable (Matrix.of fun i j : Fin N ↦ decide (i = j)) d := by
  apply IsDisjunct.isSeparable
  intro S _ j hj
  refine ⟨j, by simp, fun k hk ↦ ?_⟩
  simp [show j ≠ k from fun e ↦ hj (e ▸ hk)]

-- An all-zero column cannot be distinguished from the empty selection.
example : ¬ IsDisjunct (Matrix.of fun _ _ : Fin 1 ↦ false) 1 := by
  intro h
  obtain ⟨i, hi, _⟩ := h ∅ (by simp) 0 (by simp)
  exact Bool.noConfusion hi
