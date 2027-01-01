/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.NPComplete.CliqueFixedFractionMemNP

/-! # Tests for the fixed-fraction CLIQUE verifier -/

namespace CSLibExtTest.Complexity.NPComplete.CliqueFixedFractionMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.CliqueFixedFraction

example (p q : ℕ) (hp : 0 < p) (hpq : p < q) :
    cliqueFixedFractionDec p q ∈ Cslib.Complexity.NP :=
  cliqueFixedFraction_mem_NP p q hp hpq

local notation "Certificate" => ℕ × List ℕ × List ℕ

-- Empty graph, empty clique: both frame counts are zero.
example : verify 1 2 (bitEncode ((0, []) : CliqueFixedFractionInstance),
    bitEncode ((0, [], []) : Certificate)) = true := by
  rw [verify_iff _ _ (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

-- Reverse orientation and an isolated vertex: the clique meets the 2/3 threshold exactly.
private abbrev g : CliqueFixedFractionInstance := (3, [(1, 0)])

example : verify 2 3 (bitEncode g, bitEncode ((6, [0, 0, 0], [0, 1]) : Certificate)) = true := by
  rw [verify_iff _ _ (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

-- At 1/2 the threshold is not integral: the pair passes, a singleton does not.
example : verify 1 2 (bitEncode g, bitEncode ((3, [0, 0, 0], [0, 1]) : Certificate)) = true := by
  rw [verify_iff _ _ (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

example : verify 1 2 (bitEncode g, bitEncode ((3, [0, 0, 0], [0]) : Certificate)) ≠ true := by
  rw [Ne, verify_iff _ _ (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

-- Missing edges, duplicate vertices, a short dummy list and an understated product fail.
example : verify 1 2 (bitEncode g, bitEncode ((3, [0, 0, 0], [0, 2]) : Certificate)) ≠ true := by
  rw [Ne, verify_iff _ _ (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

example : verify 1 2 (bitEncode g, bitEncode ((3, [0, 0, 0], [0, 0]) : Certificate)) ≠ true := by
  rw [Ne, verify_iff _ _ (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

example : verify 1 2 (bitEncode g, bitEncode ((2, [0, 0], [0]) : Certificate)) ≠ true := by
  rw [Ne, verify_iff _ _ (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

example : verify 1 2 (bitEncode g, bitEncode ((2, [0, 0, 0], [0]) : Certificate)) ≠ true := by
  rw [Ne, verify_iff _ _ (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

-- Both orientations of one edge make the input malformed.
example : verify 1 2 (bitEncode ((2, [(0, 1), (1, 0)]) : CliqueFixedFractionInstance),
    bitEncode ((2, [0, 0], [0, 1]) : Certificate)) ≠ true := by
  rw [Ne, verify_iff _ _ (bitDecode_bitEncode _) (bitDecode_bitEncode _)]
  unfold WellFormed
  decide

-- A truncated number frame cannot start an instance.
example (w : List Bool) : verify 1 2 ([true], w) = false := by
  have h : bitDecode (α := CliqueFixedFractionInstance) [true] = none := rfl
  simp [verify, h]

end CSLibExtTest.Complexity.NPComplete.CliqueFixedFractionMemNP
