/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinaryMemNP

/-!
# CONSISTENT FINITE AUTOMATON over a binary alphabet: verifier tests

The instance asks to accept `1` and to reject the empty string and `11`. The certificate runs `1`
from state `0` to state `1`, leaves the empty string at `0`, and runs `11` from `0` to `1` and back
to `0`.

* It is accepted with the bound `K = 2` and rejected with `K = 1`, where state `1` is out of range.
* With `K = 3`, a run whose second step does not start where the first ends is rejected, and so are
  two steps from state `0` on the letter `1` to different states.
* A letter `2`, the bound `K = 0` and a truncated certificate are rejected.
-/

namespace CSLibExtTest.Complexity.NPComplete.ConsistentFiniteAutomatonBinaryMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ConsistentFiniteAutomatonBinary

example : consistentFiniteAutomatonBinaryDec ∈ Cslib.Complexity.NP :=
  consistentFiniteAutomatonBinary_mem_NP

-- A certificate: the initial state, then a final state and steps for each string of `P` and `N`.
private abbrev Cert := ℕ × List (ℕ × List (ℕ × ℕ × ℕ)) × List (ℕ × List (ℕ × ℕ × ℕ))

-- Accept `1`, reject the empty string and `11`, with at most `K` states.
private def inst (K : ℕ) : ConsistentFiniteAutomatonBinaryInstance := ([[1]], [[], [1, 1]], K)

private def runs : Cert := (0, [(1, [(0, 1, 1)])], [(0, []), (0, [(0, 1, 1), (1, 1, 0)])])

-- Two states suffice, one does not.
example : verify (bitEncode (inst 2), bitEncode runs) = true := by decide +kernel

example : verify (bitEncode (inst 1), bitEncode runs) = false := by decide +kernel

-- With `K = 3` the same certificate is accepted.
example : verify (bitEncode (inst 3), bitEncode runs) = true := by decide +kernel

-- The run on `11` jumps from state `1` to a step starting in state `2`.
example : verify (bitEncode (inst 3),
    bitEncode ((0, [(1, [(0, 1, 1)])], [(0, []), (0, [(0, 1, 1), (2, 1, 0)])]) : Cert)) =
    false := by decide +kernel

-- State `0` on the letter `1` leads to `1` in one run and to `2` in another.
example : verify (bitEncode (inst 3),
    bitEncode ((0, [(1, [(0, 1, 1)])], [(0, []), (0, [(0, 1, 2), (2, 1, 0)])]) : Cert)) =
    false := by decide +kernel

-- Malformed instances and a truncated certificate.
example : verify (bitEncode (([[2]], [], 2) : ConsistentFiniteAutomatonBinaryInstance),
    bitEncode ((0, [(0, [(0, 2, 0)])], []) : Cert)) = false := by decide +kernel

example : verify (bitEncode (([], [], 0) : ConsistentFiniteAutomatonBinaryInstance),
    bitEncode ((0, [], []) : Cert)) = false := by decide +kernel

example : verify (bitEncode (inst 2), (bitEncode runs).dropLast) = false := by decide +kernel

end CSLibExtTest.Complexity.NPComplete.ConsistentFiniteAutomatonBinaryMemNP
