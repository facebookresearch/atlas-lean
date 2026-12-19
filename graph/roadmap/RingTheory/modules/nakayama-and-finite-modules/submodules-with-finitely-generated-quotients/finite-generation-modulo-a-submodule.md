# Finite generation modulo a submodule

Let $M$ be a left module over a unital ring $R$, not necessarily commutative. A submodule $N\subseteq M$ has a **finitely generated quotient** if the quotient left module $M/N$ is finitely generated over $R$. In terms of representatives, this means there are finitely many $x_1,\ldots,x_r\in M$ whose classes span $M/N$.

The finiteness condition is on generators of the quotient, not on generators of $N$ or on the number of cosets.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, (4.6), p. 19, for quotient modules and their quotient maps in the commutative-ring setting. The predicate for left modules over arbitrary rings is the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Submodule.CoFG](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Finiteness/Cofinite.lean#L33 "Submodule.CoFG").
