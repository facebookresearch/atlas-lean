# A unit test for locality using complementary elements

Let $R$ be a ring with identity and $0\ne1$; its multiplication need not commute. Suppose that for every $x\in R$, at least one of $x$ and $1-x$ has a two-sided multiplicative inverse. Then $R$ is local: whenever $a+b=1$, at least one of $a,b$ is a unit.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.18.3, Tag 00E9](https://stacks.math.columbia.edu/tag/00E9), implication (4) to (1), for nonzero commutative rings; the lemma does not treat noncommutative rings.
- Mathlib uses [IsLocalRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Defs.lean#L28 "IsLocalRing") for locality.
- Mathlib: [IsLocalRing.of_isUnit_or_isUnit_one_sub_self](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Basic.lean#L100 "IsLocalRing.of_isUnit_or_isUnit_one_sub_self").
