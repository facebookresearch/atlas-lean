# Minimum distinct distances in the plane and in space

The [TOPP 39 question](minimum-number-of-distinct-distances.md) asks for bounds on the minimum number of distances among sets of a prescribed size. A lower bound must hold for every point set. An upper bound needs only one construction for each size. Neither is a bound on the number of pairs realizing one prescribed distance.

- [The question and its convention](minimum-number-of-distinct-distances.md)
- [Guth–Katz's planar lower bound](planar-distinct-distances-lower-bound.md)
- [Ordered distance energy and rigid motion fibers](ordered-distance-energy-and-rigid-motion-fibers.md)
- [Counting rich nontranslation motions gives a distance lower bound](counting-rich-nontranslation-motions-gives-a-distance-lower-bound.md)
- [Rotations that carry one point to another form a line in space](rotations-between-points-as-lines-in-space.md)
- [At most four n lines of a planar set lie on one regulus](lines-of-rotations-on-a-regulus.md)
- [The square-grid upper bound in the plane](square-grid-distinct-distances-upper-bound.md)
- [Solymosi–Vu's three-dimensional lower bound](solymosi-vu-three-dimensional-distances.md)
- [Tardos's planar pinned distinct-distances bound](tardos-planar-pinned-distances.md)
- [Solymosi–Vu's dimension transfer for distinct distances](solymosi-vu-distinct-distances-dimension-transfer.md)
- [The one-dimension recurrence for distinct distances](solymosi-vu-distinct-distances-one-step.md)
- [The hyperplane concentration bound for distinct distances](solymosi-vu-hyperplane-concentration.md)
- [A point-balanced partition for spheres](solymosi-vu-sphere-partition.md)
- [The elementary pinned distinct-distances bound](elementary-pinned-distances.md)
- [The lattice-box upper bound in higher dimensions](lattice-box-distinct-distances-upper-bound.md)

## What is counted

A nonempty set in TOPP 39 counts zero as well as the positive distances. Adding zero increases the count by exactly one and does not change the asymptotic orders. The positive-distance convention is convenient in the proofs: an ordered pair of distinct points then has positive length. It does not require the point set to be in general position.

## The planar bounds count different things

In Guth–Katz §2, let $Q(P)$ be the ordered quadruples whose first and second ordered pairs have equal positive lengths. If $m_r$ counts ordered pairs at length $r>0$, then the sum of the $m_r$ is $n(n-1)$ and $|Q(P)|=\sum_r m_r^2$. Lemma 2.1 follows by Cauchy–Schwarz. Proposition 2.2 bounds the quadruples by $O(n^3\log n)$, giving the lower bound $\Omega(n/\log n)$ for the number of lengths.

Proposition 2.3 assigns each quadruple a unique orientation-preserving rigid motion taking the first ordered pair to the second. For a motion $g$, the number of such quadruples is $k(k-1)$ when $k=|P\cap g(P)|$ (Lemma 2.4). The motion count in Proposition 2.5 converts this to the quadruple bound: the number of motions with at least $k$ matches is $O(n^3/k^2)$ for $2\le k\le n$, and summing the weights $2k-2$ yields the logarithm. The incidence stage uses the line model for rotations and treats translations separately. The incidence estimate is about those motions, not an assumption that different quadruples give different motions.

In the other direction, the square grid has squared distances that are sums of two squares bounded by twice the square of its side length in lattice spacings. The Landau–Ramanujan count bounds the number of available squared lengths. The resulting $O(n/\sqrt{\log n})$ construction does not match the logarithm in the lower bound.

## Three and more dimensions

The integer-box construction needs only that squared lengths are nonnegative integers in a bounded range. With side size $\lceil n^{1/d}\rceil$, it gives $O_d(n^{2/d})$ distances. In particular, the upper bound in dimension three is $O(n^{2/3})$. For a published lower estimate in dimension three, Solymosi–Vu, Theorem 1.1(a), gives $\Omega(n^{0.5643})$. Their dimension-transfer argument uses a planar input but does not identify the three-dimensional distance count with a planar one. These two results give distinct bounds, not an exact order.

## Sources

- [The Open Problems Project, problem 39](https://topp.openproblem.net/p39), Statement.
- L. Guth and N. H. Katz, [*On the Erdős distinct distances problem in the plane*](https://doi.org/10.4007/annals.2015.181.1.2), *Annals of Mathematics* 181 (2015), 155–190, Theorem 1.1, §§1–2; [author version, arXiv:1011.4105v3](https://arxiv.org/abs/1011.4105v3), same theorem and §§1–2.
- J. Solymosi and V. H. Vu, [*Near optimal bounds for the Erdős distinct distances problem in high dimensions*](https://doi.org/10.1007/s00493-008-2099-1), *Combinatorica* 28 (2008), 113–125, §1, Theorems 1.1(a) and 1.2(a).
