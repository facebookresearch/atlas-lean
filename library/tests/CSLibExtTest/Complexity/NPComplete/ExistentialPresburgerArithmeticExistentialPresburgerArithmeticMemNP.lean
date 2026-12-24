/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ExistentialPresburgerArithmeticExistentialPresburgerArithmeticMemNP

/-!
# Tests for the existential Presburger verifier

One verifier must handle a satisfiable conjunction, an impossible inequality, an invalid
coefficient count, a missing atom and an incomplete bitstring.
-/

namespace CSLibExtTest.Complexity.NPComplete.ExistentialPresburgerArithmetic

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.ExistentialPresburgerArithmetic
open MetaMathlibExt.Complexity.NPComplete.NonTautology (parse)

private def feasible : ExistentialPresburgerArithmeticInstance :=
  (2, [([2, 0], 1, [0, 3], 0), ([0, 1], 0, [1, 0], 0)],
    [(0, 0), (0, 1), (1, 0), (2, 0)])

private def impossible : ExistentialPresburgerArithmeticInstance :=
  (1, [([2], 1, [2], 0)], [(0, 0)])

private def shortRow : ExistentialPresburgerArithmeticInstance :=
  (2, [([2], 1, [0, 3], 0)], [(0, 0)])

private def missing : ExistentialPresburgerArithmeticInstance :=
  (1, [([1], 0, [1], 0)], [(0, 1)])

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime R ∧
    let accepts (x : List Bool) := ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w)
    accepts (bitEncode feasible) ∧ ¬ accepts (bitEncode impossible) ∧
    ¬ accepts (bitEncode shortRow) ∧ ¬ accepts (bitEncode missing) ∧ ¬ accepts [] := by
  classical
  obtain ⟨p, R, hr, h⟩ := existentialPresburgerArithmetic_mem_NP
  refine ⟨p, R, hr, ?_⟩
  have bad : bitDecode (α := ExistentialPresburgerArithmeticInstance) [] = none := rfl
  simp only [← h, existentialPresburgerArithmeticDec, bitDecode_bitEncode, decide_eq_true_eq, bad]
  refine ⟨⟨by unfold WellFormed feasible; decide, _, rfl, [2, 3], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨_, E, hE, y, _, he⟩
    have hp : parse impossible.2.2 = some (.atom ((0 : ℕ) : WithBot ℕ)) := rfl
    rw [hp, Option.some.injEq] at hE
    subst E
    change atomValue ([2], 1, [2], 0) y = true at he
    simp [atomValue] at he
  · exact fun hx => (by unfold WellFormed shortRow; decide : ¬ WellFormed shortRow) hx.1
  · exact fun hx => (by unfold WellFormed missing; decide : ¬ WellFormed missing) hx.1
  · decide

end CSLibExtTest.Complexity.NPComplete.ExistentialPresburgerArithmetic
