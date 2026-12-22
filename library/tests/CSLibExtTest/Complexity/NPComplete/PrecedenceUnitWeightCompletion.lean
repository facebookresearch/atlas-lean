/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion

/-!
# Tests of the unit-weight completion time verifier theorem

The same polynomial-time relation must admit a short witness on a noncanonical encoding
of an empty schedule and no short witness on a well-formed cycle.
-/

namespace CSLibExtTest.Complexity.NPComplete.PrecedenceUnitWeightCompletion

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.PrecedenceUnitWeightCompletion

-- The final payload `[false]` decodes to the positive bound `2`.
private theorem empty_accept : precedenceUnitWeightCompletionDec [false, false, false] = true := by
  have hd : bitDecode (α := PrecedenceUnitWeightCompletionInstance) [false, false, false] =
      some ([], [], 2) := rfl
  simp only [precedenceUnitWeightCompletionDec, hd, decide_eq_true_eq]
  exact ⟨⟨by intro p hp; contradiction, by simp, by decide⟩, [], by decide, by simp, by decide⟩

private def cycle : PrecedenceUnitWeightCompletionInstance :=
  ([(1, 1), (1, 1)], [(0, 1), (1, 0)], 3)

private theorem cycle_reject : precedenceUnitWeightCompletionDec (bitEncode cycle) = false := by
  simp only [precedenceUnitWeightCompletionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
  rintro ⟨-, js, -, hp, -⟩
  exact lt_asymm (hp (0, 1) (by decide)) (hp (1, 0) (by decide))

example : ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime v ∧
    (∃ w : List Bool, w.length ≤ p.eval 3 ∧ v ([false, false, false], w) = true) ∧
    ¬∃ w : List Bool, w.length ≤ p.eval (bitEncode cycle).length ∧
      v (bitEncode cycle, w) = true := by
  obtain ⟨p, v, hv, hs⟩ := precedenceUnitWeightCompletion_mem_NP
  refine ⟨p, v, hv, (hs _).mp empty_accept, ?_⟩
  rw [← hs, cycle_reject]
  decide

end CSLibExtTest.Complexity.NPComplete.PrecedenceUnitWeightCompletion
