/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeClosure.ResidueCancellation

open Finset MathlibExt.NumberTheory.PrimeClosure

example {w q : ℕ} [NeZero q] (hw : 1 ≤ w) (hq : 1 < q) (b : ℕ) :
    ‖∑ x : ZMod q, (residueMass (primorial w) b x : ℂ) * ZMod.stdAddChar x‖ ≤ 1 / (w : ℝ) := by
  simpa [hq.ne'] using residue_cancellation hw b (1 : ZMod q) isUnit_one
