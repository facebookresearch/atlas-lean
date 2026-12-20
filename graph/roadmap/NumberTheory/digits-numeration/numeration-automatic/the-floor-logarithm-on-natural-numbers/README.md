# The floor logarithm on natural numbers

For a natural base $b\ge2$ and positive integer $n$, the natural-number logarithm $L_b(n)$ is the greatest natural $e$ with $b^e\le n$. The definition returns zero for $n=0$ or $b\le1$.

## Idea

The powers mark thresholds, so the logarithm stays constant between two successive thresholds. For instance, the binary thresholds surrounding $13$ are $8$ and $16$.

## Statements

- [The largest exponent whose power does not exceed the argument](the-largest-exponent-whose-power-does-not-exceed.md) — `Nat.log`.

## In Mathlib

- [`Nat.log_eq_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Log.lean#L198 "Nat.log_eq_iff") — characterisation by two adjacent powers.
- [`Int.log_natCast`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Int/Log.lean#L74 "Int.log_natCast") — agreement with the integer-valued logarithm on natural inputs.
