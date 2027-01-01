/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Patch

/-! # Composition across a single downward-facing address -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman

private def upper : Patch := ⟨6, 6, [], [2], [], [⟨(2, 5), 2, .n⟩]⟩

private def lower : Patch :=
  ⟨6, 6, [2], [], [⟨(2, 0), 1, .we⟩, ⟨(2, 2), 0, .n⟩], [⟨(2, 1), 1, .we⟩]⟩

private theorem top : upper.Valid := by constructor <;> decide +kernel

private theorem bottom : lower.Valid := by constructor <;> decide +kernel

example : (upper.stack lower).Valid := top.stack bottom rfl rfl

example : ((upper.beside upper).stack (lower.beside lower)).Valid :=
  (top.beside top rfl).stack (bottom.beside bottom rfl) rfl rfl

example : (upper.beside upper).outs = [2, 8] := by decide

example : ¬ (lower.stack lower).Valid := by
  intro h
  exact (by decide : ¬ (Patch.addresses (lower.stack lower).gates false ++
    Patch.line 12 []).Perm (Patch.addresses (lower.stack lower).signals true ++
    Patch.line 0 [2])) h.balance
