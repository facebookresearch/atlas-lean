# A prime kernel for a homomorphism into a semiring without zero divisors

Let $R$ and $S$ be semirings with identity, not necessarily commutative.
Assume $0\ne 1$ in $S$ and that $uv=0$ in $S$ implies $u=0$ or $v=0$.
For any unital semiring homomorphism $f:R\to S$, its kernel
$\{x\in R:f(x)=0\}$ is a prime ideal of $R$. Here a prime ideal is a proper
left ideal such that if a product belongs to it, then at least one factor does.

## Sources

- Mathlib, [`RingHom.ker_isPrime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Maps.lean#L846 "RingHom.ker_isPrime"), with the conventions for [left ideals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Defs.lean#L39 "Ideal") and [primality](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Prime.lean#L40 "Ideal.IsPrime").
