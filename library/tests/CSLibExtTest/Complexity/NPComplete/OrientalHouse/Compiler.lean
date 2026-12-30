/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Compiler

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Plan

private def single : Plan := ⟨1, 1, [], by decide, by decide⟩

-- A single crossing has opposite conditions at its two horizontal caps.
example : single.gate (0, 544) ∧ single.gate (127, 544) ∧
    single.invert ⟨(0, 544), (4, 544)⟩ := by decide +kernel

example (P : Plan) (i j : ℕ) (hi : i < P.rows) (hj : j + 1 < P.cols) :
    P.invert (east i j) = false := P.unsigned ⟨i, j, hi, by omega, .inl ⟨hj, rfl⟩⟩
