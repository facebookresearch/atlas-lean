/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.StringMatching.Manacher
meta import CSLibExt.Algorithms.Lean.StringMatching.Manacher

/-! # Exact word-RAM runs of Manacher's scan -/

open Cslib.Computability.Machines.WordRAM Cslib.Algorithms.Lean.StringMatching

-- At the minimum address width, read the radius table and the (start, length) registers
-- only if the program halts after exactly the given number of instructions.
private def manacherResult (s : List Nat) (steps : Nat) : Option (List Nat × Nat × Nat) := do
  let b := (3 * s.length + 1).log2 + 1
  let out ← runExact manacherProgram steps (manacherInput s (BitVec.ofNat b))
  let table := List.ofFn fun c : Fin (2 * s.length + 1) ↦
    (out.mem ⟨s.length + 1 + c.val, by omega⟩).toNat
  return (table, (out.reg 11).toNat, (out.reg 12).toNat)

-- A terminal gap even on empty input; a singleton wins despite its zero radius.
#guard manacherResult [] 20 == some ([0], 0, 0)
#guard manacherResult [7] 62 == some ([0, 0, 0], 0, 1)

-- An even optimum, then a later odd optimum that beats an even one of equal radius.
#guard manacherResult [2, 0, 1, 1, 0] 311 == some ([0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0], 1, 4)
#guard manacherResult [1, 1, 0, 1] 254 == some ([0, 0, 1, 0, 0, 1, 0, 0, 0], 1, 3)

-- Center 7 extends its mirror's radius; center 9 clips the radius at 5 from two to one.
#guard manacherResult [0, 1, 0, 1, 0, 1] 415 == some ([0, 0, 0, 1, 0, 2, 0, 2, 0, 1, 0, 0, 0], 0, 5)
