# Straightedge stages with a supplied circle

Let $P$ be a finite set of marked points in $\mathbb R^2$ and $\Gamma$ a supplied circle of positive radius. Its center is not marked by the rule itself. No lines are given initially.

An adversary supplies a quadruple $A$ of distinct points. It is **admissible** if no three of the four are collinear and no two of the six joining segments are parallel. These conditions apply to the quadruple itself, not to its position relative to $P$ or $\Gamma$.

Start with $P_0(A)$ consisting of $P$ and the four points of $A$, and with $L_0(A)=\varnothing$. For $n\ge 0$, keep all previous marks and lines and make these additions:

- To form $L_{n+1}(A)$, add every complete line through two distinct points of $P_n(A)$. For endpoints $u,v$, the direction is $v-u$.
- To form $P_{n+1}(A)$, add every intersection of distinct nonparallel lines of $L_n(A)$ and every point where a line of $L_n(A)$ meets $\Gamma$. A tangent adds its contact point and a secant adds both intersections.

There are no further choices or circle drawings. The tests in these rules concern distinctness, collinearity, parallelism and which intersections exist. A target $a$ is **constructible** if for every admissible $A$ there is a finite $n$ with $a\in P_n(A)$. The stage may depend on $A$. This condition asks for occurrence, not a test that singles out $a$ among the marks.

## Depends on

- [The line through a point in a given direction](../../../polygon-geometry/polygons/illumination-of-mirrored-rooms/line-through.md)

## Proof depends on

None.

## Sources

- Arseniy Akopyan and Roman Fedorov, [*Two circles and only a straightedge*](https://arxiv.org/abs/1709.02562v2), *Proceedings of the American Mathematical Society* 147 (2019), 91–102, arXiv v2 of December 25, 2017, §5, p. 9, algorithm preceding Proposition 15, and Remark 16, p. 10.
