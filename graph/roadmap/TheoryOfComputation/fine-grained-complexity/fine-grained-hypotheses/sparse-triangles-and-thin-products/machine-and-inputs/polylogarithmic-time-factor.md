# A polylogarithmic factor in one-size word-RAM time

For a size-indexed problem $Q$ and a real $a$, the bound $\widetilde O(n^a)$ means that for **each** natural input-magnitude exponent $\kappa$ there exists a natural logarithm exponent $e$ for which the fixed-$\kappa$ power-log bound holds. Thus one program, slope and real constant serve all sizes, instances with input-list magnitudes at most $n^\kappa$, and admissible widths, with time at most $C(n^a(\log n)^e+1)$. The exponent $e$ may depend on $\kappa$, not on the instance, its size or its width.

## Depends on

- [Power and logarithm time bounds for a one-size word-RAM problem](power-log-time-for-a-word-ram-problem.md)

## Proof depends on

None.

## Sources

- anthropics/formal-math, [`SolvedInPolylogTime`](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/PaperStatements.lean#L3346-L3351).
