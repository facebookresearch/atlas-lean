/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.NonTautologyMemNP

/-!
# NON-TAUTOLOGY certificate tests

Use a noncanonical encoding of the variable count `2` for `u₀ → u₁`. Contrast this with
`u₀ → u₀`, a stack underflow followed by a variable, and a variable outside the declared range.
-/

namespace CSLibExtTest.Complexity.NPComplete.NonTautologyMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.NonTautology
open Cslib.Logic.LegacyPL

example : ∃ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool),
    MetaMathlibExt.ComplexityTheory.IsPolyTime R ∧
    let accepts := fun x : List Bool =>
      ∃ w : List Bool, w.length ≤ p.eval x.length ∧ R (x, w) = true
    accepts (delimit [false] ++ bitEncode ([(0, 0), (0, 1), (4, 0)] : List (ℕ × ℕ))) ∧
    ¬ accepts (bitEncode ((1, [(0, 0), (0, 0), (4, 0)]) : NonTautologyInstance)) ∧
    ¬ accepts (bitEncode ((1, [(1, 0), (0, 0)]) : NonTautologyInstance)) ∧
    ¬ accepts (bitEncode ((1, [(0, 1)]) : NonTautologyInstance)) := by
  classical
  obtain ⟨p, R, hR, h⟩ := nonTautology_mem_NP
  refine ⟨p, R, hR, ?_⟩
  have hd : bitDecode (α := NonTautologyInstance)
      (delimit [false] ++ bitEncode ([(0, 0), (0, 1), (4, 0)] : List (ℕ × ℕ))) =
      some (2, [(0, 0), (0, 1), (4, 0)]) := rfl
  simp only [← h, nonTautologyDec, hd, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by unfold WellFormed; decide, _, rfl, fun x => decide (x = 0), rfl⟩, ?_, ?_, ?_⟩
  · rintro ⟨-, E, hE, σ, he⟩
    have hp : parse [(0, 0), (0, 0), (4, 0)] = some
        (.imp (.atom ((0 : ℕ) : WithBot ℕ)) (.atom ((0 : ℕ) : WithBot ℕ))) := rfl
    rw [hp, Option.some.injEq] at hE
    subst E
    simp [Proposition.evalBool] at he
  · exact fun ha => (by unfold WellFormed; decide : ¬ WellFormed (1, [(1, 0), (0, 0)])) ha.1
  · exact fun ha => (by unfold WellFormed; decide : ¬ WellFormed (1, [(0, 1)])) ha.1

end CSLibExtTest.Complexity.NPComplete.NonTautologyMemNP
