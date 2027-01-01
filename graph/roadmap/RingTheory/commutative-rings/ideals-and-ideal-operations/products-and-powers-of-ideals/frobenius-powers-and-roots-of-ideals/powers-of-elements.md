# Powers of elements of a left ideal

Let $R$ be a semiring with identity, not necessarily commutative, and let $J$ be a left ideal of $R$. For every $x\in J$ and every nonnegative integer $n$,

$$
x^n\in J^n.
$$

Here $J^n$ is the ordinary ideal power, with $J^0=R$ and $J^{n+1}=J^nJ$. The convention $x^0=1$ includes $x=0$.

## Sources

- Mathlib, [`Ideal.pow_mem_pow`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Operations.lean#L280 "Ideal.pow_mem_pow").
