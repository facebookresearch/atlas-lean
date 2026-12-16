# Valuation rings are integrally closed

Let $K$ be a field with a multiplicative valuation $w$ taking values in a linearly ordered
commutative group with zero. Let $O$ be a commutative ring with identity and $i:O\to K$ an
injective unital ring map. Suppose its image consists exactly of the $y\in K$ with $w(y)\leq1$.
Then $O$ is integrally closed: every element of its fraction field that satisfies a monic
polynomial over $O$ already belongs to $O$.

## Sources

- Allen Altman and Steven Kleiman, [*A Term of Commutative Algebra*](https://web.mit.edu/18.705/www/13Ed.pdf), September 1, 2013 version, Exercise 26.5, p. 157, and its solution, p. 246.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, [Lemma 10.50.3 (Tag 00IC)](https://stacks.math.columbia.edu/tag/00IC).

The cited algebra texts state normality for a valuation ring in its fraction field.

- Pinned formal statement: [Valuation.Integers.isIntegrallyClosed](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/Integral.lean#L79 "Valuation.Integers.isIntegrallyClosed").
- Canonical valuation realizing an abstract valuation ring as its ring of integers: [ValuationRing.integers](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/ValuationRing.lean#L259 "ValuationRing.integers").
