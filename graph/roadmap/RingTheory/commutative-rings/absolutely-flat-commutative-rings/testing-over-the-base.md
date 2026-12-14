# A maximal-localization test for flatness over the base

Let $M$ be a semimodule over a commutative semiring $R$. For a maximal ideal $\mathfrak m$, write $M_{\mathfrak m}$ for the localization of $M$ at $\mathfrak m$, obtained by inverting $R\setminus\mathfrak m$, and regard it as an $R$-semimodule. If every $M_{\mathfrak m}$ is flat **over $R$**, then $M$ is flat over $R$. The flatness hypothesis in this implication refers to the original scalars, not to a separately chosen module structure over another ring.

## Sources

- The Stacks Project, *Commutative Algebra*, [Tag 00HT](https://stacks.math.columbia.edu/tag/00HT), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, parts (2) and (4), for rings: part (4) tests the localized module over the localized ring; part (2) compares the two scalar rings. The pinned implication uses flatness over the original semiring.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Proposition (13.46), p. 82, with flatness over the localized rings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Module.flat_of_localized_maximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Flat/Localization.lean#L75 "Module.flat_of_localized_maximal").
