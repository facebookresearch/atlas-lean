/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PancakeFlipping.Guard

/-!
# Completing both calls

With both payloads empty, a delayed call immediately followed by the
pending store wins exactly when the sorted interval with the same
suffix wins.
-/

open MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

example (bit : Bool) (s : List ℕ) :
    let g : Switch := ⟨0, [], []⟩
    Wins (delay 0 ++ g.pending bit ++ s) ↔ Wins (segment 0 57 ++ s) := by
  intro g
  have h : Acts (if bit then g.A else g.B) [] s (· = s) := by
    intro x _ _
    simp [g]
  simpa using! g.second bit (inside_nil []) h
