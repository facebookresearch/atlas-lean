# Enlarging the submodule preserves finite generation of its quotient

Let $M$ be a left module over a unital ring $R$, and let $S\subseteq T$ be submodules of $M$. If $M/S$ is finitely generated over $R$, then $M/T$ is finitely generated over $R$.

The implication runs from the quotient by the smaller submodule to the quotient by the larger one. No finiteness assumption on $M$, $S$ or $T$ themselves is required.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (4.8) and diagram (4.8.1), pp. 19–20, for the quotient map between these nested quotients over a commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.CoFG.of_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Cofinite.lean#L67 "Submodule.CoFG.of_le").
