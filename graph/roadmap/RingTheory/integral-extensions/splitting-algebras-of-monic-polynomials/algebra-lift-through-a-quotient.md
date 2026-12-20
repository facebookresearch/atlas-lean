# The induced algebra map recovers the original map on representatives

Let $R$ be a commutative semiring with identity. Let $P$ be a ring with identity and $B$ a semiring with identity, both $R$-algebras. Let $I$ be a two-sided ideal of $P$, and write $q:P\to P/I$ for the quotient map. Given an $R$-algebra map $h:P\to B$ with $h(a)=0$ for every $a\in I$, its induced $R$-algebra map $\bar h:P/I\to B$ satisfies $\bar h\circ q=h$.

## Sources

- Mathlib, [`Ideal.Quotient.liftₐ_comp`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/Quotient/Operations.lean#L481-L503).
