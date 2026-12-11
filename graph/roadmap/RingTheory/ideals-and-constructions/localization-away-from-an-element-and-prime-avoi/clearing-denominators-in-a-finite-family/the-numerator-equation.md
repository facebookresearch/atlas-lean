# The image of a chosen numerator

Let $R$ and $S$ be commutative semirings with identity, let $M$ be a multiplicative submonoid of $R$, and let the structure map $\ell:R\to S$ exhibit $S$ as the localization of $R$ at $M$. For an index set $J$, a map $x:J\to S$ and a finite subset $F\subseteq J$, choose a common denominator $d\in M$ for the values on $F$. For each $i\in F$, let $a_i$ be the numerator chosen in $R$ after clearing by that $d$. Then in $S$ one has

$$\ell(a_i)=\ell(d)\,x(i).$$

The integer multiple on the right is specified in $S$; the numerator on the left is a choice in $R$. This identity does not identify a unique preimage in $R$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsLocalization.map_integerMultiple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integer.lean#L125 "IsLocalization.map_integerMultiple").
