# Every left ideal in a left Noetherian Bézout semiring is principal

Let $R$ be a unital semiring which is left Noetherian and has the Bézout property for left ideals. Then every left ideal of $R$ is principal: for any left ideal $I$ there is an $a\in R$ with $I=Ra$. Here left Noetherian means that $R$, considered as a left semimodule over itself, has every subsemimodule finitely generated.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00FM](https://stacks.math.columbia.edu/tag/00FM), Algebra §10.31, opening paragraph, for the finite-generation characterization of Noetherian commutative rings.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 0ASR](https://stacks.math.columbia.edu/tag/0ASR), Definition 15.126.5(1), for the Bézout property in domains. The implication for semirings and left ideals is the pinned statement.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PrincipalIdealDomain.lean#L119 "IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout").
