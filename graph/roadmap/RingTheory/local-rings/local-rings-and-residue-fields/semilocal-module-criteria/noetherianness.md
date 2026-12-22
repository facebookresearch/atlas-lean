# Noetherianness from the maximal localizations of a semilocal semiring

Let $R$ be a commutative semiring with identity whose set of maximal ideals is finite. For each such ideal $\mathfrak m$, let $A_{\mathfrak m}$ be any commutative $R$-algebra realizing the localization that inverts $R\setminus\mathfrak m$. If every $A_{\mathfrak m}$ is Noetherian, then $R$ is Noetherian. In the conclusion this means that every ideal of $R$ has a finite generating set.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00FM](https://stacks.math.columbia.edu/tag/00FM), Algebra §10.31, opening paragraph, for the finite-generation test for Noetherian commutative rings and Lemma 10.31.1 for localization of a Noetherian ring. The **converse under finiteness of the maximal spectrum**, over semirings, is the pinned statement.
- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), 1 September 2013, Exercise (13.44), p. 82, for maximal-local testing of generators in the commutative ring case.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsNoetherianRing.of_isLocalization_maximal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalProperties/Semilocal.lean#L98 "IsNoetherianRing.of_isLocalization_maximal").
