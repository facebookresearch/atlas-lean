# Homomorphisms out of a localization are determined on the base

Let $R$ be a commutative semiring with identity, $M$ a multiplicative submonoid of $R$, and $S$ a commutative $R$-algebra that is a localization of $R$ at $M$. Write $\iota:R\to S$ for the structure map. Let $T$ be a semiring with identity, not necessarily commutative. If two unital semiring homomorphisms $j,k:S\to T$ satisfy $j\circ\iota=k\circ\iota$, then $j=k$.

## Sources

- Mathlib, [`IsLocalization.ringHom_ext`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Defs.lean#L540-L543 "IsLocalization.ringHom_ext").
