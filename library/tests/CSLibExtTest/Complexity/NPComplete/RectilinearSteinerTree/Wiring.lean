/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Wiring

open MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree Board Patch Patch.Zone

-- With just one row, each top pair communicates through its shared side.
example (b : Board) (hr : b.rows = 1) (f : Loc → Zone → Prop) (h : b.Respects f)
    (j : ℕ) (hj : j < b.vars) : f (0, 2 * j) above ↔ f (0, 2 * j + 1) above :=
  h.wiring.pair _ (by omega) (by unfold width; omega) (by omega)
