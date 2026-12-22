# Clearing denominators preserves the size of a finite set

Let $R$ and $S$ be commutative semirings with identity, let $M$ be a multiplicative submonoid of $R$, and let the structure map $\ell:R\to S$ exhibit $S$ as the localization of $R$ at $M$. Assume equality in $R$ is decidable. For a finite subset $E\subseteq S$, use its elements as indices. Choose one $d_E\in M$ clearing all of $E$ and, for each $x\in E$, choose $a_x\in R$ with $\ell(a_x)=\ell(d_E)x$. Let $N_E=\{a_x:x\in E\}$ be the resulting finite set in $R$. The two finite sets have the same cardinality:

$$|N_E|=|E|.$$

This counts distinct chosen numerators, one for each distinct value of $E$. It does not count all possible numerators for a given value. The statement includes $E=\varnothing$.

## Sources

- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsLocalization.card_finsetIntegerMultiple](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Integer.lean#L162 "IsLocalization.card_finsetIntegerMultiple").
