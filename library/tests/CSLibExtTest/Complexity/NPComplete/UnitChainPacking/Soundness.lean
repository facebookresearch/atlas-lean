/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.UnitChainPacking.Soundness

open MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

example (u : Fin 4 → ℕ) (hu : Fits 2 u) (hc : ∑ j, (u j + 1) ≤ 6) :
    ∑ j, (u j)^2 = 2 := by
  have h := hu.full_sum (T := 2) (by simp) hc (fun n => n^2)
  exact h
