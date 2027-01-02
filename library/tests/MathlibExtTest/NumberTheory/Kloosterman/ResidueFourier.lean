/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.ResidueFourier

open Finset MetaMathlibExt.Kloosterman

example :
    ∑ k : ZMod 2, ‖ZMod.dft (fun i : ZMod 2 ↦ (i.val : ℂ)) k‖ ≤
      2 * (2 * 2 * Real.log (Real.exp 1 * 2)) := by
  simpa only [Nat.cast_ofNat] using sum_dft_val_norm (n := 2) le_rfl
