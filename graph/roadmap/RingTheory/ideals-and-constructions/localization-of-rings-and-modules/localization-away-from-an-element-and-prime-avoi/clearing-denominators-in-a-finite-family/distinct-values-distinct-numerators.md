# An injective family has distinct chosen numerators

Let $R$ and $S$ be commutative semirings with identity, let $M$ be a multiplicative submonoid of $R$, and let the structure map $\ell:R\to S$ exhibit $S$ as the localization of $R$ at $M$. For an index set $J$, a map $x:J\to S$ and a finite subset $F\subseteq J$, choose a common denominator $d\in M$ for the values on $F$. Suppose $x$ is injective on $J$. For each $i\in F$ let $a_i\in R$ be the chosen numerator for $x(i)$ at denominator $d$. The map

$$F\longrightarrow R,\qquad i\longmapsto a_i$$

is injective. The injectivity hypothesis is on the original family $x$, not on the structure map $\ell$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsLocalization.integerMultiple_injective](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integer.lean#L129 "IsLocalization.integerMultiple_injective").
