# Allowing no prime denominators recovers the Dedekind domain

Let $R$ be a Dedekind domain with fraction field $K$. For a set $S$ of height-one primes of $R$, the ring of $S$-integers consists of the elements of $K$ integral at every height-one prime outside $S$. Here integrality at a prime means that its multiplicative valuation is at most one.

For $S=\varnothing$, this ring is the smallest $R$-subalgebra of $K$, namely the image of $R$ in $K$.

## Sources

- [Mathlib, `IsDedekindDomain.integer_empty`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/DedekindDomain/SInteger.lean#L124-L129).
