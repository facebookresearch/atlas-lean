/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MinimumLengthGeneratorSequenceMemNP

/-!
# MINIMUM LENGTH GENERATOR SEQUENCE NP membership tests

The tests take the transpositions `(0 1)` and `(1 2)` of `{0, 1, 2}` as generators and the cycle
`0 ↦ 1 ↦ 2 ↦ 0`, their product, as target. The instance is a yes-instance with `K = 2` and with
`K = 3`, and a no-instance with `K = 1`. The last test states the membership in NP of the decision
problem.

The case analysis of the no-instance follows the proof that the square of the cycle needs two
generators in `CSLibExtTest.Complexity.NPComplete.MinimumLengthGeneratorSequenceDefs`.
-/

namespace CSLibExtTest.Complexity.NPComplete.MinimumLengthGeneratorSequenceMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumLengthGeneratorSequence

-- The transpositions `(0 1)` and `(1 2)`, the target `0 ↦ 1 ↦ 2 ↦ 0`, and `K` in unary.
private abbrev twoSwaps (K : List Bool) : MinimumLengthGeneratorSequenceInstance :=
  (3, [[1, 0, 2], [0, 2, 1]], [1, 2, 0], K)

private theorem twoSwaps_wellFormed (K : List Bool) (hK : K ≠ []) (hKt : ∀ b ∈ K, b = true) :
    WellFormed (twoSwaps K) :=
  ⟨show ∀ g ∈ [[1, 0, 2], [0, 2, 1]], g.Perm (List.range 3) by decide,
    show [1, 2, 0].Perm (List.range 3) by decide,
    ⟨[0, 1], show ∀ j ∈ [0, 1], j < 2 by decide,
      (by decide : ∀ x < 3, product (twoSwaps []) [0, 1] x = apply [1, 2, 0] x)⟩, hK, hKt⟩

-- The sequence `0, 1` has the target as product.
private theorem two_accepted :
    minimumLengthGeneratorSequenceDec (bitEncode (twoSwaps [true, true])) = true := by
  classical
  simp only [minimumLengthGeneratorSequenceDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨twoSwaps_wellFormed _ (by simp) (by simp), [0, 1], by simp, by decide, by decide⟩

-- With `K = 1` the sequence is empty or one generator, and none of these has the target as
-- product: the empty product fixes `0`, the first generator fixes `2` and the second fixes `0`.
private theorem one_rejected :
    minimumLengthGeneratorSequenceDec (bitEncode (twoSwaps [true])) = false := by
  classical
  simp only [minimumLengthGeneratorSequenceDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  intro h
  obtain ⟨w, hl, hj, hx⟩ := h.2
  have h₀ := hx 0 (by decide)
  have h₂ := hx 2 (by decide)
  match w, hl, hj with
  | [], _, _ => exact absurd h₀ (by decide)
  | [0], _, _ => exact absurd h₂ (by decide)
  | [1], _, _ => exact absurd h₀ (by decide)
  | [j + 2], _, hj => exact absurd (hj _ List.mem_cons_self) (by simp)
  | _ :: _ :: _, hl, _ => simp at hl

/-- A longer bound keeps the instance with two allowed generators a yes-instance. -/
example : minimumLengthGeneratorSequenceDec (bitEncode (twoSwaps [true, true, true])) = true := by
  classical
  simp only [minimumLengthGeneratorSequenceDec, bitDecode_bitEncode, decide_eq_true_eq]
  exact ⟨twoSwaps_wellFormed _ (by simp) (by simp), [0, 1], by simp, by decide, by decide⟩

/-- MINIMUM LENGTH GENERATOR SEQUENCE belongs to NP. -/
example : minimumLengthGeneratorSequenceDec ∈ Cslib.Complexity.NP :=
  minimumLengthGeneratorSequence_mem_NP

end CSLibExtTest.Complexity.NPComplete.MinimumLengthGeneratorSequenceMemNP
