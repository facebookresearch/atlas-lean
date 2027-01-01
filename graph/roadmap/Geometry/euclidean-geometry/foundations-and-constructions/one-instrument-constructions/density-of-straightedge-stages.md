# Density from four auxiliary points in general position

For a finite marked set $P\subseteq\mathbb R^2$ and a supplied circle $\Gamma$ of positive radius, let $P_n(A)$ be the marked points after $n$ straightedge stages with auxiliary quadruple $A$. Suppose that the four auxiliary points are distinct, no three are collinear and no two of their six joining segments are parallel. Then

$$
\bigcup_{n\ge 0} P_n(A)
$$

is dense in the Euclidean plane: every nonempty open disk contains a point marked at some finite stage.

## Depends on

- [Straightedge stages with a supplied circle](straightedge-stages-with-a-supplied-circle.md)
- [Dense subset of a topological space](../../../../Topology/topological-spaces/open-and-closed-sets/dense-subset.md)
- [Open balls](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [Four points generate a dense set by joins and line intersections](density-by-line-intersections.md), applied to $A$ alone.
- [Bounding recurrences by a monotone map](../../../../Order/ordered-sets/monotone-functions-maxima-and-minima/bounding-recurrences-by-a-monotone-map/bounding-recurrences-by-a-monotone-map.md). Order pairs of point and line sets by coordinatewise inclusion. Let $F$ retain the pair and add all joins and line–line intersections allowed by the old pair. Compare one move at a time from $A$ with the full stages from $P$, $A$ and $\Gamma$: a single move adds at most what $F$ adds, and a full stage adds at least that much.
- [A set is dense iff it meets every nonempty basis element](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/dense-iff-meets-nonempty-basis-elements.md)

## Sources

- Arseniy Akopyan and Roman Fedorov, [*Two circles and only a straightedge*](https://arxiv.org/abs/1709.02562v2), *Proceedings of the American Mathematical Society* 147 (2019), 91–102, arXiv v2 of December 25, 2017, §2, Remark 5(iv), p. 3, and §5, proof of Proposition 15, pp. 9–10 (not read; unverified).
