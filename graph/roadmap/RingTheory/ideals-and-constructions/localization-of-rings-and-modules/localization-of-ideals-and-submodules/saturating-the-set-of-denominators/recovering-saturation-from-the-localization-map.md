# A common localization map determines the saturated denominators

Let $S$ and $T$ be multiplicative subsets containing $1$ in a commutative ring $R$ with identity. Suppose one unital map $\iota:R\to A$ to a commutative ring makes $A$ a localization at $S$ and also a localization at $T$. Then

$$\operatorname{Sat}(S)=\operatorname{Sat}(T).$$

In other words, an element of $R$ divides a member of $S$ exactly when it divides a member of $T$. The hypotheses impose no inclusion between $S$ and $T$, and the conclusion identifies their saturations, not necessarily the original sets. Both localization properties refer to the same $R$-algebra structure, not just to isomorphic underlying rings.

## Sources

- A. Altman and S. Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (11.9)(3), p. 67 (solution p. 196), for the comparison of the canonical localizations **under the assumption** $S\subseteq T$. The statement above, for arbitrary $S,T$ and one fixed localization map, is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsLocalization.ext_saturation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/Saturation.lean#L47 "IsLocalization.ext_saturation").
