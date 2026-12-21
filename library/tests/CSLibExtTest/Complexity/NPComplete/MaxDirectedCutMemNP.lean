/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.MaxDirectedCutMemNP

/-!
# MAX DIRECTED CUT certificate tests

Exercise the verifier on selections from the same graph, a repeated arc in two different
encodings, a zero threshold and undecodable bit strings.
-/

namespace CSLibExtTest.Complexity.NPComplete.MaxDirectedCutMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MaxDirectedCut

example : maxDirectedCutDec ∈ Cslib.Complexity.NP := maxDirectedCut_mem_NP

private abbrev instanceBits :=
  bitEncode ((3, [(0, 1), (0, 2), (1, 0)], 2) : MaxDirectedCutInstance)

-- Two arcs sharing a tail can leave the same side. Order in the certificate does not matter.
example : verify (instanceBits, bitEncode ([(0, 2), (0, 1)] : List (ℕ × ℕ))) = true := by
  rw [verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed separated
  decide

-- Opposite arcs cannot both leave the same side.
example : verify (instanceBits, bitEncode ([(0, 1), (1, 0)] : List (ℕ × ℕ))) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed separated
  decide

-- The arcs are separated, but `1 → 2` is not an input arc.
example : verify (instanceBits, bitEncode ([(0, 2), (1, 2)] : List (ℕ × ℕ))) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed separated
  decide

-- A single crossing arc does not meet the bound.
example : verify (instanceBits, bitEncode ([(0, 1)] : List (ℕ × ℕ))) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed separated
  decide

-- A noncanonical payload for `2` is allowed when the two arcs are distinct.
example : verify (instanceBits, delimit (delimit [] ++ [false]) ++
    delimit (delimit [] ++ [true])) = true := by
  have hd : bitDecode (α := List (ℕ × ℕ)) (delimit (delimit [] ++ [false]) ++
      delimit (delimit [] ++ [true])) = some [(0, 2), (0, 1)] := by decide +kernel
  rw [verify_iff (bitDecode_bitEncode _) hd]
  unfold WellFormed separated
  decide

-- An input with identical repeated frames is rejected even with a valid single crossing arc.
example : verify (bitEncode ((2, [(0, 1), (0, 1)], 1) : MaxDirectedCutInstance),
    bitEncode ([(0, 1)] : List (ℕ × ℕ))) = false := by
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  simp [WellFormed]

-- A second copy of `0 → 2` written with the shorter payload `[false]` still counts as a repeat.
example : verify (instanceBits, delimit (delimit [] ++ [false]) ++
    delimit (delimit [] ++ [false, true])) = false := by
  have hd : bitDecode (α := List (ℕ × ℕ)) (delimit (delimit [] ++ [false]) ++
      delimit (delimit [] ++ [false, true])) = some [(0, 2), (0, 2)] := by decide +kernel
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) hd]
  simp

example : verify (bitEncode ((1, [], 0) : MaxDirectedCutInstance), []) = false := by
  have hd : bitDecode (α := List (ℕ × ℕ)) [] = some [] := rfl
  rw [← Bool.not_eq_true, verify_iff (bitDecode_bitEncode _) hd]
  simp [WellFormed]

example (w : List Bool) : verify ([true], w) = false := by
  have hd : bitDecode (α := MaxDirectedCutInstance) [true] = none := rfl
  simp [verify, hd]

example (x : List Bool) : verify (x, [true]) = false := by
  have hd : bitDecode (α := List (ℕ × ℕ)) [true] = none := rfl
  simp [verify, hd]

end CSLibExtTest.Complexity.NPComplete.MaxDirectedCutMemNP
