# Four equivalent finiteness and factorization conditions on a Bézout domain

Suppose $R$ is a commutative integral domain with identity in which every finitely generated ideal is principal. The following four conditions on $R$ are equivalent:

1. $R$ is Noetherian.
2. Every ideal of $R$ is principal.
3. Every nonzero nonunit admits a factorization into irreducibles, unique up to reordering and replacing factors by associates.
4. Every ascending chain of principal ideals stabilizes.

In the fourth condition it is only chains of *principal* ideals that are tested; the first condition concerns all ideals.

## Sources

- Katie Christensen, Ryan Gipson and Hamid Kulosman, [*A New Characterization of Principal Ideal Domains*](https://arxiv.org/pdf/1805.10374v1), arXiv:1805.10374v1 (25 May 2018), §1, p. 2, for the definitions and implications from a PID to unique factorization and the ascending chain condition on principal ideals; §2, pp. 4–5, including the discussion before Theorem 2.3, for the reverse implication in a Bézout domain.
- The Stacks Project, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Tag 00FM](https://stacks.math.columbia.edu/tag/00FM), Algebra §10.31, opening paragraph, for the Noetherian condition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsBezout.tfae](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Bezout.lean#L53 "IsBezout.tfae").
