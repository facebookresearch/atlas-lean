/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Logic

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse.Logic

example : run (some false) false false = some [false, true] := by decide +kernel

example : ¬ ArraySat 1 1 [false, false] := by
  rw [array_iff]
  rintro ⟨a, h⟩
  obtain ⟨j, hj, he⟩ := h 0 (by decide)
  have : j = 0 := by omega
  subst j
  change none = some (a 0) at he
  contradiction

example : ArraySat 0 0 [] := by
  rw [array_iff]
  exact ⟨fun _ => false, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
