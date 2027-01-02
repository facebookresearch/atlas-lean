# Lifting a homomorphism through a localization

Let $R$, $S$ and $T$ be commutative semirings with identity. Let $M$ be a multiplicative submonoid of $R$ and $S$ an $R$-algebra that is a localization of $R$ at $M$, with structure map $\iota:R\to S$. Suppose $g:R\to T$ is a unital semiring homomorphism and $g(m)$ is a unit for every $m\in M$.

The **lift** of $g$ is the unital semiring homomorphism $S\to T$ given on fractions by

$$
\iota(a)\,\iota(m)^{-1}\longmapsto g(a)\,g(m)^{-1}
\qquad(a\in R,\ m\in M).
$$

Here the inverses are those of units. If $0\in M$, both $S$ and $T$ are zero semirings.

## Sources

- Mathlib, [`IsLocalization.lift`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Defs.lean#L485-L507 "IsLocalization.lift").
