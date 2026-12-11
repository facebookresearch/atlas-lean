# Guth–Katz's planar distinct-distances lower bound

There are absolute constants $c>0$ and $n_0\ge2$ such that every set $P$ of $n\ge n_0$ distinct points in the Euclidean plane determines at least $cn/\log n$ distinct **positive** distances. Including the distance from a point to itself increases the count by one and preserves the lower bound.

## Depends on

- [Distance set of a finite point set](../../../../part-01/distinct-and-unit-distances/distance-set.md), here counted without zero.

## Proof depends on

Use the energy inequality in Lemma 2.1 and the equal-positive-length quadruple bound in Proposition 2.2. The latter comes from counting orientation-preserving motions by the number of point matches, then applying the incidence bound. The argument is for arbitrary planar point sets, not only sets with a condition on collinearity.

## Expansion

The [proof outline](README.md) separates the Cauchy–Schwarz step from the motion count. The next pieces are the exact quadruple-to-motion multiplicity, the translation contribution, and the incidence bound for the rotation lines. The loss $\log n$ appears when summing over match multiplicities; do not replace the final bound by the larger square-grid order.

## Sources

- L. Guth and N. H. Katz, [*On the Erdős distinct distances problem in the plane*](https://doi.org/10.4007/annals.2015.181.1.2), *Annals of Mathematics* 181 (2015), 155–190, Theorem 1.1; [arXiv:1011.4105v3](https://arxiv.org/abs/1011.4105v3), Theorem 1.1 and §2, Lemma 2.1 and Propositions 2.2–2.5.
