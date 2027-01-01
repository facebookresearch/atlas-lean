/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.Sort.RadixMultiplicityWordRAM
meta import all CSLibExt.Algorithms.Lean.Sort.RadixMultiplicityWordRAM
meta import all CSLibExt.Computability.Machines.WordRAM

/-! # Tests for radix sorting with multiplicity extraction on the word RAM -/

namespace CSLibExtTest.Algorithms.Lean.Sort.RadixMultiplicityWordRAM

open Cslib.Computability.Machines.WordRAM Cslib.Algorithms.Lean.WordRAM Cslib.Algorithms.Lean.TimeM

/-- Runs the program for `κ` passes on the list `x` with 16-bit words and `4 * x.length + 3` cells
for exactly `t` instructions, and returns the first `m` cells if it halts then. -/
private meta def output (κ : ℕ) (x : List ℕ) (t m : ℕ) : Option (List ℕ) :=
  let start : State 16 (4 * x.length + 3) :=
    ⟨0, fun _ => 0, fun a => BitVec.ofNat 16 ((x.length :: x).getD a 0)⟩
  (runExact (program κ) t start).map fun s =>
    ((List.finRange _).take m).map fun a => (s.mem a).toNat

-- Two passes in base 10 on eight keys with repetitions, in the least memory the proof allows.
#guard output 2 [8, 3, 0, 8, 1, 3, 0, 8] 1017 9 == some [4, 0, 2, 1, 1, 3, 2, 8, 3]
#guard output 2 [8, 3, 0, 8, 1, 3, 0, 8] 1016 9 == none

-- Three passes, with keys that need all three digits.
#guard output 3 [124, 5, 0, 124, 77, 5, 5, 99, 343, 342, 99] 1922 15 ==
  some [7, 0, 1, 5, 3, 77, 1, 99, 2, 124, 2, 342, 1, 343, 1]

-- The empty list, with and without passes, and no pass on a list of zeros.
#guard output 0 [] 19 1 == some [0]
#guard output 3 [] 148 1 == some [0]
#guard output 0 [0, 0, 0] 76 3 == some [1, 0, 3]

-- With the full address space the theorem needs no condition on the memory.
example (κ : ℕ) : ∃ (P : List Instruction) (c C : ℕ), ∀ w : ℕ → ℕ, (∀ m, m ≤ 2 ^ w m) →
    ∀ x : List ℕ, (∀ a ∈ x, a < (x.length + 2) ^ κ) →
      c * Nat.log 2 (x.length + 2) ≤ w (x.length + 1) →
      ∃ t ≤ C * (x.length + 1), ∃ s,
        RunsIn P w (fun m => 2 ^ w m)
          (fun i : Fin (x.length + 1) => BitVec.ofNat _ (x.length :: x)[i]) t s ∧
        (s.mem ⟨0, Nat.two_pow_pos _⟩).toNat = (runLengthMultiplicityEncoding x).length := by
  obtain ⟨P, c, C, hsize, hrun⟩ := exists_program_runLengthMultiplicityEncoding κ
  refine ⟨P, c, C, fun w hw x hx hlog => ?_⟩
  obtain ⟨t, ht, s, hs, hout⟩ :=
    hrun w _ (fun m => ⟨hw m, le_rfl⟩) x hx hlog (hsize _ _ hlog).2
  exact ⟨t, ht, s, hs, (hout 0 _ rfl).2⟩

end CSLibExtTest.Algorithms.Lean.Sort.RadixMultiplicityWordRAM
