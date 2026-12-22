/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Int.Defs
import Lean.Elab.Tactic.Omega

/-!
# Integer-time clock and sampled-cell phases

The original mega-cell uses a 586-tick clock with a 22-tick pulse. Its exact signal kinds
combine this clock with the cell value in the current cycle; negative-time cell history is
false. The phase lemmas below are derived here for these definitions, including the
conditions under which a delayed clock samples the following cycle.

## References

* [Myreen and Carneiro,
  *GOL in GOL in HOL: Verified Circuits in Conway's Game of Life*
  (`gol_in_gol_paramsLib.sml`, `period` and `pulse`; `gol_in_gol_circuit2Script.sml`,
  `e_clock_def`, `e_cell_def`, `e_eval_def`)][myreenCarneiro2025GolFormalization]
-/

@[expose] public section

namespace Cslib.Computability.GameOfLife.Signals

/-- The original clock period is 586 circuit ticks.

Source: [Myreen and Carneiro,
*GOL in GOL in HOL: Verified Circuits in Conway's Game of Life*
(`gol_in_gol_paramsLib.sml`, `period`)][myreenCarneiro2025GolFormalization]. -/
def clockPeriod : ℕ := 586

/-- The original clock pulse width is 22 circuit ticks.

Source: [Myreen and Carneiro,
*GOL in GOL in HOL: Verified Circuits in Conway's Game of Life*
(`gol_in_gol_paramsLib.sml`, `pulse`)][myreenCarneiro2025GolFormalization]. -/
def pulseWidth : ℕ := 22

/-- At every integer time `n`, return true exactly when the Euclidean remainder
`n % 586` is less than 22, including negative times.

Source: [Myreen and Carneiro,
*GOL in GOL in HOL: Verified Circuits in Conway's Game of Life*
(`gol_in_gol_circuit2Script.sml`, `e_clock_def`)][myreenCarneiro2025GolFormalization]. -/
def clock (n : ℤ) : Bool := decide (n % 586 < 22)

/-- Let `env` be a Boolean sequence indexed by natural numbers. At nonnegative integer
time `n`, read `env` at index `⌊n / 586⌋`; at negative time, return false.

Source: [Myreen and Carneiro,
*GOL in GOL in HOL: Verified Circuits in Conway's Game of Life*
(`gol_in_gol_circuit2Script.sml`, `e_cell_def`)][myreenCarneiro2025GolFormalization]. -/
def cellAt (env : ℕ → Bool) (n : ℤ) : Bool := if 0 ≤ n then env (n.toNat / 586) else false

/-- The five exact signal forms: clock, its negation, the current cell, the current
cell conjoined with the clock, and the current cell conjoined with the clock's negation.
At integer time `s`, the clock is true exactly when the Euclidean remainder `s % 586`
is below 22. For a Boolean sequence `env` indexed by natural numbers, the current cell
is false for `s < 0` and otherwise reads `env` at index `⌊s / 586⌋`.

Source: [Myreen and Carneiro,
*GOL in GOL in HOL: Verified Circuits in Conway's Game of Life*
(`gol_in_gol_circuit2Script.sml`, the `evalue` datatype)][myreenCarneiro2025GolFormalization]. -/
inductive ExactKind where
  | clock | notClock | thisCell | thisCellClock | thisCellNotClock
  deriving DecidableEq

/-- At integer time `n` under cell history `env`, evaluate `.clock` as `clock n`,
`.notClock` as its negation, `.thisCell` as `cellAt env n`, `.thisCellClock` as their
conjunction, and `.thisCellNotClock` as the cell conjoined with the clock's negation.
Here the clock is true exactly when the Euclidean remainder `n % 586` is below 22.
The history `env` is a Boolean sequence indexed by natural numbers; its sample is
false for `n < 0` and otherwise reads `env` at index `⌊n / 586⌋`.

Source: [Myreen and Carneiro,
*GOL in GOL in HOL: Verified Circuits in Conway's Game of Life*
(`gol_in_gol_circuit2Script.sml`, `e_eval_def`)][myreenCarneiro2025GolFormalization]. -/
def ExactKind.eval (env : ℕ → Bool) (n : ℤ) : ExactKind → Bool
  | .clock => Cslib.Computability.GameOfLife.Signals.clock n
  | .notClock => !(Cslib.Computability.GameOfLife.Signals.clock n)
  | .thisCell => cellAt env n
  | .thisCellClock => Cslib.Computability.GameOfLife.Signals.clock n && cellAt env n
  | .thisCellNotClock => cellAt env n && !(Cslib.Computability.GameOfLife.Signals.clock n)

/-- At integer time `s`, the clock is true exactly when the Euclidean remainder
`s % 586` is below 22. For every integer `n`, shifting by 586 preserves this Boolean
value: `clock (n + 586) = clock n`. -/
theorem clock_periodic (n : ℤ) : clock (n + 586) = clock n := by
  have h : (n + 586) % 586 = n % 586 := by omega
  simp only [clock, h]

/-- Let `env` be a Boolean sequence indexed by natural numbers. At integer time `s`,
its sample `cellAt env s` is false for `s < 0` and otherwise reads `env` at index
`⌊s / 586⌋`. For integer times `u ≤ t ≤ u + 22`, if the Euclidean remainder
`t % 586` is at least 22, then `cellAt env u = cellAt env t`. -/
theorem cellAt_eq_of_notClock (env : ℕ → Bool) (t u : ℤ)
    (hu : u ≤ t) (ht : t ≤ u + 22) (hp : 22 ≤ t % 586) :
    cellAt env u = cellAt env t := by
  by_cases htn : 0 ≤ t
  · have hun : 0 ≤ u := by omega
    have hq : u.toNat / 586 = t.toNat / 586 := by omega
    simp only [cellAt, ite_eq_left hun, ite_eq_left htn, hq]
  · have hun : ¬0 ≤ u := by omega
    simp only [cellAt, ite_eq_right hun, ite_eq_right htn]

/-- At integer time `s`, the clock is true exactly when the Euclidean remainder
`s % 586` is below 22. For natural `n` and `deadline` and integer delay `d`, assume
`deadline ≤ d + 586`, `d ≤ -22`, and `clock (n - d) = true`. Then
`deadline ≤ n % 586`, `0 ≤ n - d`, and `(n - d).toNat / 586 = n / 586 + 1`. -/
theorem clock_next_cycle (n deadline : ℕ) (d : ℤ)
    (hd : (deadline : ℤ) ≤ d + 586) (hp : d ≤ -22)
    (hc : clock ((n : ℤ) - d) = true) :
    deadline ≤ n % 586 ∧ 0 ≤ (n : ℤ) - d ∧
      ((n : ℤ) - d).toNat / 586 = n / 586 + 1 := by
  have hphase : ((n : ℤ) - d) % 586 < 22 := of_decide_eq_true hc
  omega

end Cslib.Computability.GameOfLife.Signals
