# Correcting an approximate quotient with the shifted divisor

Let $I$ be an ideal in a commutative unital ring $A$. For $g\in A[[X]]$, take $d$ to be the first index of a nonzero coefficient modulo $I$, or zero if there is none. Assume the coefficient $g_d$ is a unit in $A$. Define the shift $T_d(s)=\sum_{i\ge0}s_{i+d}X^i$. The series $T_d(g)$ has unit constant coefficient $g_d$, so it is invertible.

For a dividend $f\in A[[X]]$, the quotient approximants are defined by

$$q_0=0,\qquad q_{k+1}=q_k+T_d(f-gq_k)\,T_d(g)^{-1}.$$

The correction shifts the **residual** $f-gq_k$ and divides by the shifted series $T_d(g)$, not by $g$. Every finite step makes sense without completing $A$.

## Related results

- [The unit coefficient that permits Weierstrass division](divisor-test.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [PowerSeries.IsWeierstrassDivisorAt.seq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L216 "PowerSeries.IsWeierstrassDivisorAt.seq").
