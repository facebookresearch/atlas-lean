# Stopping times

A random time $\tau$ valued in a preordered time set with infinity adjoined is a stopping time for a filtration if, for each time $t$, the event $\{\tau≤t\}$ belongs to the sigma-algebra at $t$.

## Idea

The observer must be able to tell whether stopping has already happened. The observer need not know in advance precisely when it will happen.

## Statements

- [Observable stopping decisions](observable-stopping-decisions.md) (`MeasureTheory.IsStoppingTime`)

## In Mathlib

- [`MeasureTheory.stoppedProcess`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Stopping.lean#L839 "MeasureTheory.stoppedProcess"): freezing a process at a random time.
