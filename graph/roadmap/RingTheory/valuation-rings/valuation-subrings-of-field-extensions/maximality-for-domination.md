# Valuation subrings are the maximal elements for domination

Fix a field $K$ and a local subring $A\subseteq K$. The following conditions are equivalent:

1. The only local subring $B$ of $K$ that contains $A$ and satisfies $\mathfrak m_B\cap A=\mathfrak m_A$ is $A$ itself.
2. $A$ is the underlying local ring of a valuation subring of $K$.

The first condition is maximality among local subrings for **domination**, not maximality among proper subrings for inclusion.

## Sources

- Allen Altman and Steven Kleiman, *A Term of Commutative Algebra*, 1 September 2013, <https://web.mit.edu/18.705/www/13Ed.pdf>, Exercise (26.9), p. 158, and solution p. 246.
- The Stacks Project, revision 58aa52616ac4dd2abbe09658e4f090f126371076, Algebra, [Definition 10.50.1(2), Tag 00I9](https://stacks.math.columbia.edu/tag/00I9), the maximality definition inside the fraction field, as compared with Exercise (26.9) in a given ambient field.
- The mathlib Community, *mathlib4*, revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [LocalSubring.isMax_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Valuation/LocalSubring.lean#L106 "LocalSubring.isMax_iff").
