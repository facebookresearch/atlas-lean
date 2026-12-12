# The reduced numerator is a root of the scaled polynomial

Let $A$ be a unique factorization domain with fraction field $K$. For $x\in K$, let $a\in A$ and $0\ne b\in A$ be its chosen reduced numerator and denominator: $x=a/b$ and every common divisor of $a$ and $b$ is a unit. If $p\in A[X]$ vanishes at $x$ in $K$, scale $p$ by $b$ as follows. For $p\ne0$ of degree $d$, replace the coefficient $p_i$ in each degree $i\le d$ by $p_i b^{d-i}$; for $p=0$, take the zero polynomial. The resulting polynomial has $a$ as a root **in $A$**.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [num_isRoot_scaleRoots_of_aeval_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/RationalRoot.lean#L49 "num_isRoot_scaleRoots_of_aeval_eq_zero").
