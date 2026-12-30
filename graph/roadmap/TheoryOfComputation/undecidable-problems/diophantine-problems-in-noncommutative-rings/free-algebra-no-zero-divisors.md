# Absence of zero divisors in a free associative algebra

Let $R$ be a commutative semiring with identity such that $rs=0$ implies $r=0$ or $s=0$ for all $r,s\in R$. For every set $A$, the same property holds in the [free associative algebra](free-associative-algebra.md): for $P,Q\in R\langle A\rangle$,

$$
PQ=0 \quad\Longrightarrow\quad P=0\ \text{or}\ Q=0.
$$

Neither $0\ne 1$ in $R$ nor a nonempty set of generators is required.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`FreeAlgebra.instNoZeroDivisors`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/FreeAlgebra.lean#L460-L462).
