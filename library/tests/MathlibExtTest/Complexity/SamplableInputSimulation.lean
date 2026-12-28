/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SamplableInputSimulation
import Mathlib.Tactic

/-! # Uniform inputs with cancelling raw acceptance gaps

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.8, Problem 7.9, p. 274. The balanced-input counterexample, count
diagnostics, and tie case below are examples supplied here, not examples from the exercise.
-/

open SamplableInputSimulation Finset
open scoped BigOperators

private def noisy (x : Bool) (r : Fin 4) := if r = 0 then !x else x
private def G (_ : Fin 2) : Fin 4 := 0

-- For each label, three out of four ideal tapes work. The two generated tapes always fail.
example : (∀ x, #{r | noisy x r = x} = 3) ∧
    (∀ x, simulate (d := 1) G noisy x = (!x, 2)) := by decide

-- Both raw acceptance probabilities on uniform inputs are 1/2; comparing upward shifts alone
-- would miss that the deterministic answer is wrong on *both* labels.
example : #{v : Bool × Fin 2 | noisy v.1 (G v.2) = true} = 2 ∧
    #{v : Bool × Fin 4 | noisy v.1 v.2 = true} = 4 := by decide

-- The ordinary comparison gets no seed or label. Its disagreement rates are 12/16 on the
-- generator and 12/32 on ideal challenges, so the signed gap is +3/8.
example : #{v : Fin 2 × Bool × Fin 4 | compareRuns id noisy noisy (G v.1) v.2 = true} = 12 ∧
    #{v : Fin 4 × Bool × Fin 4 | compareRuns id noisy noisy v.1 v.2 = true} = 12 := by decide

-- A nonuniform input sampler can repeat inputs. A reference sharing the challenge tape would
-- always agree on ideal runs, whereas a fresh reference disagrees on 24 of these 64 draws.
example : let sam : Fin 4 → Bool := fun u => decide (u = 0)
    #{v : Fin 4 × Fin 4 × Fin 4 | compareRuns sam noisy noisy v.1 v.2 = true} = 24 ∧
    (∀ (u : Fin 4) (r : Fin 4), compareRuns sam noisy noisy r (u, r) = false) := by decide

-- A balanced generator multiset at a true label is an error: the vote is strict.
example : simulate (d := 1) (fun i => decide (i = 0)) (fun _ : Unit => id) () = (false, 2) :=
  by decide
