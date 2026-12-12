# Rational time bound for a one-size word-RAM problem

Let $Q$ be a size-indexed problem and $r$ a rational exponent. For every $\kappa\in\mathbb N$ there must exist a single finite program $P$, a natural word-width slope $b$, and a function $T:\mathbb N\to\mathbb N$ satisfying the integer-power bound of exponent $r$. For every $n\in\mathbb N$, every instance of size $n$ whose input-list entries all have absolute value at most $n^\kappa$, and every width admissible for $b$ and the single size $n$, $P$ must return a correct verdict and output within $T(n)$ steps. The separately supplied header $n$ is not tested against $n^\kappa$. Correctness includes sizes zero and one even though the integer-power inequality starts at two.

## Depends on

- [Integer-power bound for a natural step budget](integer-power-step-bound.md)
- [Correctness of one run on a size-indexed problem](correct-one-size-word-ram-run.md)
- [Admissible word widths](admissible-word-width.md)

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`Problem.SolvedInTime`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L60-L70).
