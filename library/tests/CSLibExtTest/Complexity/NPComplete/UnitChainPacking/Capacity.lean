/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Capacity

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example (u : Fin 6 → ℕ) (h : Fits 2 u) (hc : ∑ j, (u j + 1) ≤ 12) :
    ∀ j, u j < 3 :=
  (h.saturated (T := 3) (by simp) (by change _ ≤ 12; exact hc)).2.1

example : fullCost 3 0 = 0 := by simp [fullCost]
