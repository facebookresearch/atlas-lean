/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.UniformJobMakespan
import Mathlib.Tactic

/-! # Small uniform load-balancing games

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 8.14, p. 169 (uniform mixed machine choices). The exact three-job occupancy and expectation checks, and the single-job and deterministic-deviation checks, are proved here. -/

open Finset MathlibExt.GameTheory.UniformJobMakespan MathlibExt.GameTheory.LoadBalancing
open MathlibExt.Probability.Combinatorics.BallsIntoBins (maxLoad)
open MathlibExt.GameTheory.MixedNashExistence Convexity

-- Of the 27 placements of three jobs, 6 are permutations and 3 send every job to one machine.
-- In particular taking the maximum after averaging each machine's load gives the wrong answer.
example : expectedMaximum 3 = 17 / 9 ∧
    (∀ j : Fin 3, (∑ f : Fin 3 → Fin 3, load (fun _ => 1) f j) / 27 = 1) := by
  constructor
  · have total : ∑ f : Fin 3 → Fin 3, maxLoad f = 51 := by decide
    have cast := congrArg (Nat.cast : ℕ → ℝ) total
    push_cast at cast; unfold expectedMaximum; rw [cast]; norm_num
  · intro j
    have h := (by decide : ∀ i : Fin 3,
      ∑ f : Fin 3 → Fin 3, MathlibExt.Probability.Combinatorics.BallsIntoBins.load f i = 27) j
    have cast := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at cast
    simp only [← MathlibExt.Probability.Combinatorics.BallsIntoBins.natCast_load_eq]
    rw [cast]; norm_num

-- Against the uniform profile a deterministic switch to machine 1 is among the allowed
-- deviations, even though it assigns zero weight to two machines.
example : let u := fun (i : Fin 3) (s : Fin 3 → Fin 3) => -load (fun _ => 1) s (s i)
    expectedPayoff u (Function.update (fun _ => machineMix 3) 2 (StdSimplex.single 1)) 2 ≤
      expectedPayoff u (fun _ => machineMix 3) 2 :=
  (uniform_nash_and_optimum 3).1 2 (StdSimplex.single 1)

example : expectedMaximum 1 = 1 := by
  have h : ∑ s : Fin 1 → Fin 1, maxLoad s = 1 := by decide
  have cast := congrArg (Nat.cast : ℕ → ℝ) h; push_cast at cast
  unfold expectedMaximum; rw [cast]; norm_num
