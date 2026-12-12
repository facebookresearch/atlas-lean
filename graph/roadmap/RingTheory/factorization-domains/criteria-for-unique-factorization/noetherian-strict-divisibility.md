# Strict divisibility is well-founded in a Noetherian semiring domain

Suppose $R$ is a commutative Noetherian semiring with identity, $0\ne1$, and cancellation of nonzero multiplicative factors. Strict divisibility on $R$ is well-founded. Here $a$ strictly divides $b$ when $a\ne0$ and $b=ac$ for some nonunit $c$. Well-foundedness means that each nonempty set of elements has a member with no strict divisor in that set.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00FM](https://stacks.math.columbia.edu/tag/00FM), Algebra §10.31, opening paragraph, for the ideal-chain formulation of Noetherianness in commutative rings; [Tag 034R](https://stacks.math.columbia.edu/tag/034R), proof of Lemma 10.120.3, for the strict-divisor argument in a domain. The pinned version uses semirings.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsNoetherianRing.wfDvdMonoid](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Noetherian/UniqueFactorizationDomain.lean#L24 "IsNoetherianRing.wfDvdMonoid").
