# A finitely generated supplement gives a finitely generated quotient

Let $R$ be a unital ring and let $S,T$ be submodules of a left $R$-module $M$. If $S+T=M$ and $S$ is finitely generated, then $M/T$ is finitely generated over $R$.

The sum need not be direct: the condition is that $S$ and $T$ together span $M$, not that $S\cap T$ vanish.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (4.8), diagram (4.8.2), p. 20, for the surjection from $S$ onto $(S+T)/T$ in the commutative-ring case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.FG.cofg_of_codisjoint](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Cofinite.lean#L57 "Submodule.FG.cofg_of_codisjoint").
