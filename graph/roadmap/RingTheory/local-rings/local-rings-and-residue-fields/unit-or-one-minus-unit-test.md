# A unit test for locality using complementary elements

Suppose $A$ is a commutative ring with identity and $1\ne 0$. If every $x\in A$ satisfies $x\in A^\times$ or $1-x\in A^\times$, then $A$ is a local ring. The alternative allows both elements to be units.

## Remarks

The [sufficient condition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Basic.lean#L100 "IsLocalRing.of_isUnit_or_isUnit_one_sub_self") in Mathlib does not require multiplication to commute. The [converse for a local ring](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/LocalRing/Basic.lean#L106 "IsLocalRing.isUnit_or_isUnit_one_sub_self") is a separate theorem.

## Sources

- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Lemma 10.18.3, Tag 00E9](https://stacks.math.columbia.edu/tag/00E9), implication (4) to (1).
