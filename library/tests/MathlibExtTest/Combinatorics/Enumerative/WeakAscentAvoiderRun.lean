/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WeakAscentAvoiderRun

/-!
# Tests for symbol lists in the profiles of weak ascent sequences

The functions on symbol lists are evaluated on one profile, and the rule for runs of equal symbols
computes a step for a run of any length.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderRun

open MetaMathlibExt WeakAscentProfile
open AscentProfile (Sym anyUsed killAbove sweep)

-- An unusable letter, an unused value, and two usable letters.
local notation "profile" =>
  [Sym.dead, Sym.site false false, Sym.site true false, Sym.site true true]

example : (slots profile, uses profile) = (3, 3) := by decide

example : wipe true false profile = [.dead, .dead, .dead] ∧
    wipe false true profile = [.dead, .site false true, .site true true, .site true true] := by
  decide

example : (splits profile).map (fun s => (s.1.length, s.2.1, s.2.2.length)) =
    [(1, (false, false), 2), (2, (true, false), 1), (3, (true, true), 0)] := by decide

-- No letter may lie above a usable value of a tidy list.
example : Tidy (forbid []) [.dead, .site false false, .site true false] = False := by
  simp [Tidy, anyUsed]

example : Tidy (forbid []) [.dead, .site true false, .site false false] := by
  simp [Tidy, anyUsed]

example : Unused false [.dead, .site false false] ∧ ¬ Unused false profile := by
  simp [Unused]

-- With `201`, all values between a letter and a larger letter above it become unusable.
example (i : ℕ) : sweep (killAbove (forbid [201]) false false) true false
    (List.replicate i (.site false false) ++ [.site true false]) = [.site true true] := by
  rw [sweep_run]
  simp [killAbove, anyUsed, sweep]

end MathlibExtTest.Combinatorics.Enumerative.WeakAscentAvoiderRun
