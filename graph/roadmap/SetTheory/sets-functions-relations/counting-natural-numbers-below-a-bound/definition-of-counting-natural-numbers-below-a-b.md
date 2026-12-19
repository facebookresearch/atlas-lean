# Definition of counting natural numbers below a bound

Given a decidable predicate on the natural numbers and a natural number $n$, the count is the number of natural numbers strictly below $n$ satisfying the predicate. Write $c$ for this count and $S$ for the set of all natural numbers satisfying the predicate, with no upper bound imposed. As cardinals, $c\leq |S|$, whether or not $S$ is finite.

## Sources

- Mathlib, [`Nat.count`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Count.lean#L37 "Nat.count").
- Mathlib, [`Nat.count_le_cardinal`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/NatCount.lean#L28 "Nat.count_le_cardinal").
