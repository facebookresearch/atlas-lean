/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.HadamardAdvicePreprocessing
import Mathlib.Tactic.NormNum

/-!
# Two candidates sharing all preprocessing coins

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 7.12(3), p. 276, asks about deterministic second-stage
Hadamard decoding. The noisy two-coordinate example here is not in the exercise. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace HadamardAdvicePreprocessingTest

open Finset MathlibExt.Combinatorics.Coding.HadamardAdvicePreprocessing

/-- **A good candidate survives despite a junk entry.** The target is the first input bit.
The second candidate reads it correctly except on one of three coins; the first always returns
zero. Three shared repetitions make both basis coefficients correct on exactly twenty of the
27 tapes. The stored good entry then works on all four queries without oracle access. Seven
oracle calls are made: one to construct the candidate list and six to probe the good entry.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Problem 7.12(3), p. 276, requests deterministic evaluation. The
exact correlated success fraction and call count are computed here for a supplied predictor. -/
theorem shared_three :
    let oracle := fun x : Fin 2 → ZMod 2 ↦ decide (x 0 = 1)
    let first := fun _ : Unit ↦ Probe.query (fun _ : Fin 2 ↦ (0 : ZMod 2))
      (fun _ ↦ .pure (Vector.ofFn fun i : Fin 2 ↦ decide (i = 1)))
    let predict := fun (good : Bool) (x : Fin 2 → ZMod 2) (r : Fin 3) ↦ if good then
      Probe.query x (fun b ↦ .pure (if b ^^ decide (r = 0) then (1 : ZMod 2) else 0)) else .pure 0
    let out := fun t : Fin 3 → Fin 3 ↦ prepare oracle first predict () t
    (∀ t, (out t).2 = 7) ∧ #{t | ∃ i : Fin 2, ∀ x, eval (out t).1[i] x = x 0} = 20 ∧
      (∀ t, ¬∀ x, eval (out t).1[0] x = x 0) := by
  intro oracle first predict out
  dsimp only [out, oracle, first, predict]; decide +kernel

end HadamardAdvicePreprocessingTest
